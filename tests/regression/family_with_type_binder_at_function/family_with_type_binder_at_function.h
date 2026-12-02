#pragma once
/// @file
/// Crane bug: a type family parameter that takes a type as well as a value,
/// instantiated at a constant family whose body is a function type, gets the
/// type of the applied result as its template argument. `app2`'s
/// `P : Type -> nat -> Type` at `fun _ _ => nat -> nat` is called
/// `app2<uint64_t>` -- the type of `use2 1`, not of `use2` -- with a lambda
/// returning a closure: "no matching function for call to 'app2'". The same
/// through a rank-2 motive `P : forall A, list A -> Type` at
/// `fun _ _ => nat -> nat`: "no matching function for call to 'grect'". A
/// family over values alone (`P : nat -> Type`) is instantiated at its body
/// (`regression/type_family_constant_motive`).

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct FamilyWithTypeBinderAtFunction {
  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, uint64_t &>
  static P app2(F0 &&f, uint64_t n) {
    return crane_any_cast<P>(f(n));
  }

  static inline const List<uint64_t> use1 = app2<List<uint64_t>>(
      [](uint64_t n) {
        return List<uint64_t>::cons(
            n, List<uint64_t>::cons(n, List<uint64_t>::nil()));
      },
      3);
  static uint64_t use2(uint64_t n);

  template <typename P, typename A, typename F1>
  static P grect(const P &f, F1 &&f0, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return f;
    } else {
      const auto &[x, t] = std::get<typename List<A>::Cons>(l.v());
      return crane_any_cast<P>(f0(x, *t, grect<P, A>(f, f0, *t)));
    }
  }

  static uint64_t clos(const List<uint64_t> &l, uint64_t l0);
  static inline const uint64_t result =
      use1.length() + use2(1) +
      clos(
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
          1);
};
