#pragma once
/// @file
/// A generated inductive's converting constructor from another instantiation,
/// `template <typename U> List(const List<U> &)`, is constrained on its element
/// conversion, `crane_convertible<A, const U &>`. So `List<pb>` does not
/// convert to `List<pa>`: a C++ caller passing the wrong list to `count` is a
/// compile error, not a throw of "unreachable: inactive constructor field" on
/// the first cons cell (found in qedb). A record's conversion function to
/// another instantiation (`cell`) is constrained the same way.
/// `List<crane::obj>` still converts both ways. The converting constructor is
/// emitted only when the program erases a type; the `box` record does that.

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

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
    requires crane_convertible<A, const U &>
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

struct ListConvertUnrelatedElements {
  struct pa {
    Bool_ pa_x;
  };

  struct pb {
    Bool_ pb_y;
    Bool_ pb_z;
  };

  static Bool_ count(const List<pa> &l);

  template <typename A> struct cell {
    A cv;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const A &>
    operator cell<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const A &>) {
          return crane_convert<U>(cv);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }
  };

  static pa cell_pa(const cell<pa> &c);

  struct box {
    crane::obj bv;
  };

  using bt = crane::obj;
  static inline const box boxed = box{Bool_::TRUE_};
};
