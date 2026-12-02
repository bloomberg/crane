#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct CallableConstraintCategories {
  /// A callable parameter's constraint states the calls the body makes, with
  /// the operands' real categories: `map` hands its callback a borrowed
  /// element, CallableConstraintCategories::curry a temporary pair, `foldl` a
  /// moved accumulator.
  template <typename A> struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<lst<A>> l;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    lst() {}

    explicit lst(Nil _v) : v_(_v) {}

    explicit lst(Cons _v) : v_(std::move(_v)) {}

    static lst<A> nil() { return lst<A>(Nil{}); }

    static lst<A> cons(A a, crane::shared_child_slot<lst<A>> l) {
      return lst<A>(Cons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~lst() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<lst<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<lst<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    lst(const lst &) = default;
    lst &operator=(const lst &) = default;
    lst(lst &&) = default;
    lst &operator=(lst &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P lst_rect(P f, F1 &&f0, const lst<A> &l) {
    if (std::holds_alternative<typename lst<A>::Nil>(l.v())) {
      return f;
    } else {
      const auto &[a, l0] = std::get<typename lst<A>::Cons>(l.v());
      return f0(a, *l0, lst_rect<A, P>(std::move(f), f0, *l0));
    }
  }

  template <typename A, typename P, typename F1>
  static P lst_rec(P f, F1 &&f0, const lst<A> &l) {
    return lst_rect<A, P>(std::move(f), f0, l);
  }

  template <typename A, typename B, typename C, typename F0>
    requires std::is_invocable_r_v<C, F0 &, std::pair<A, B>>
  static C curry(F0 &&f, const A &a, const B &b) {
    return f(std::make_pair(a, b));
  }
};

struct CallableOps {
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static CallableConstraintCategories::lst<B>
  map(F0 &&f, const CallableConstraintCategories::lst<A> &l) {
    if (std::holds_alternative<
            typename CallableConstraintCategories::lst<A>::Nil>(l.v())) {
      return CallableConstraintCategories::lst<B>::nil();
    } else {
      const auto &[a, r] =
          std::get<typename CallableConstraintCategories::lst<A>::Cons>(l.v());
      return CallableConstraintCategories::lst<B>::cons(f(a), map<A, B>(f, *r));
    }
  }

  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, B &&, const A &>
  static B foldl(F0 &&f, B acc, const CallableConstraintCategories::lst<A> &l) {
    if (std::holds_alternative<
            typename CallableConstraintCategories::lst<A>::Nil>(l.v())) {
      return acc;
    } else {
      const auto &[a, r] =
          std::get<typename CallableConstraintCategories::lst<A>::Cons>(l.v());
      return foldl<A, B>(f, f(std::move(acc), a), *r);
    }
  }
};
