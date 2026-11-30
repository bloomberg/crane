#pragma once
/// @file
/// Found by Ephyra (round 21). A variant of round 20's
/// `fix_acc_empty_erased` that its fix does not cover: the local
/// fixpoint's initial accumulator is a `match` whose branches build
/// `(None, k)`, and the result is used (not discarded).
///
/// Expected: compiles; `result = 2`: over the one-string list both calls
/// return `(None, 1)`.
///
/// Fixed: compile error "no matching function for call to object of type
/// 'crane::fn\<std::pair\<std::optional\<std::string\>, uint64_t\>
/// (List\<std::string\>, std::pair\<std::optional\<std::string\>,
/// uint64_t\>)\>'":
/// the match became a conditional expression whose `None`s were built as
/// `std::optional<crane::obj>()`, so the pair did not convert.  Only an
/// argument that was itself a constructor took the callee parameter's Core
/// type as its slot; now every argument does, and the forms that hand
/// their slot on (match branches, let bodies, constructor fields) carry it
/// to the value built inside.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

template <typename A> struct List;

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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

struct FixAccMatchNoneErased {
  static std::pair<std::optional<std::string>, uint64_t>
  run(const List<uint64_t> &n);
  static inline const uint64_t result =
      run(List<uint64_t>::nil()).second +
      run(List<uint64_t>::cons(UINT64_C(5), List<uint64_t>::nil())).second;
};
