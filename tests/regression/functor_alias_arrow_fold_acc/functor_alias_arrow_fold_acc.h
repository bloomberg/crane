#pragma once
/// @file
/// Regression: `fold_left` over a list of functions whose codomain is an alias
/// hiding an arrow (`st A := nat -> A * nat`): the step's accumulator parameter
/// was written at the flattened grouping,
/// `List<crane::fn<std::pair<..>(uint64_t, uint64_t)>>`, while the accumulator
/// is the alias's curried `List<crane::fn<st<uint64_t>(uint64_t)>>`: "no
/// matching member function for call to 'fold_left'". A lambda took its slot's
/// grouping only for a parameter that is itself a function; one whose type
/// holds functions (a list of them) the slot groups otherwise through an alias
/// is now regrouped as the slot groups it. First seen inside a functor; a plain
/// Module only seemed to compile because the fold over [] was evaluated away
/// (`h2` folds over a parameter). Found by cranefuzz (round 45, default mode,
/// seed 45001). Expected: compiles; `r = 7`, `r2 = 7`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

template <typename M>
concept SIG = requires {
  typename M::t;
};

struct FunctorAliasArrowFoldAcc {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <SIG E> struct F {
    static const List<crane::fn<st<uint64_t>(uint64_t)>> &h() {
      static const List<crane::fn<st<uint64_t>(uint64_t)>> v =
          List<bool>::nil().template fold_left<
              List<crane::fn<st<uint64_t>(uint64_t)>>>(
              [](List<crane::fn<st<uint64_t>(uint64_t)>> acc, bool) {
                return acc;
              },
              List<crane::fn<st<uint64_t>(uint64_t)>>::cons(
                  [](uint64_t) {
                    return [](uint64_t s) {
                      return std::make_pair(UINT64_C(0), s);
                    };
                  },
                  List<crane::fn<st<uint64_t>(uint64_t)>>::nil()));
      return v;
    }
  };

  struct E1 {
    using t = uint64_t;
  };

  using A = F<E1>;
  static inline const uint64_t r = []() {
    auto &&_sv = A::h();
    if (std::holds_alternative<List<crane::fn<st<uint64_t>(uint64_t)>>::Nil>(
            _sv.v())) {
      return UINT64_C(100);
    } else {
      const auto &[f, _] =
          std::get<List<crane::fn<st<uint64_t>(uint64_t)>>::Cons>(_sv.v());
      return crane::apply2(f, UINT64_C(1), UINT64_C(7)).first +
             crane::apply2(f, UINT64_C(1), UINT64_C(7)).second;
    }
  }();
  static List<crane::fn<st<uint64_t>(uint64_t)>> h2(const List<bool> &l);
  static inline const uint64_t r2 = []() {
    auto &&_sv =
        h2(List<bool>::cons(true, List<bool>::cons(false, List<bool>::nil())));
    if (std::holds_alternative<List<crane::fn<st<uint64_t>(uint64_t)>>::Nil>(
            _sv.v())) {
      return UINT64_C(100);
    } else {
      const auto &[f, _] =
          std::get<List<crane::fn<st<uint64_t>(uint64_t)>>::Cons>(_sv.v());
      return crane::apply2(f, UINT64_C(1), UINT64_C(7)).first +
             crane::apply2(f, UINT64_C(1), UINT64_C(7)).second;
    }
  }();
};
