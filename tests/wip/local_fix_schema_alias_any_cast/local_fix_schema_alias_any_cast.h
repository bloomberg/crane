#pragma once
/// @file
/// Crane bug (qedb arch-p11, Cli.Translate.table_not_null): a local fixpoint
/// inside a Definition whose list argument has a `Definition` alias type
/// (`schema := list column_def`) and whose accumulator index is a `nat`.
/// Expected: `not_null m` is the list of negated `column_nullable` flags,
/// `false; true` for the table below. Actual: the generated loop converts its
/// argument with `crane::any_cast<Datatypes::List<crane::obj>>(cs)` although
/// `cs` is a `List<column_def>`, so it throws std::bad_any_cast at run time.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  template <typename U>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct LocalFixSchemaAliasAnyCast {
  struct column_def {
    uint64_t column_name;
    bool column_nullable;
  };

  using schema = List<column_def>;

  struct table_meta {
    uint64_t table_id_of;
    schema table_schema_of;
  };

  static List<bool> not_null(const table_meta &m);
  static inline const table_meta sample =
      table_meta{7, List<column_def>::cons(
                        column_def{1, true},
                        List<column_def>::cons(column_def{2, false},
                                               List<column_def>::nil()))};
};
