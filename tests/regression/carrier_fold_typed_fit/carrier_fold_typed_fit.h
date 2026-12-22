#pragma once
/// @file
/// A record with a `Type` field used as a class: `msum M` returns `car M`, and
/// `sum` calls it at `nat_monoid`, whose carrier is `nat`. The call yields
/// `nat_monoid::car`, the alias the instance's struct declares, which the IR
/// checks read as `nat`. `t = 6`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }
};

template <typename I>
concept monoid = requires {
  typename I::car;
  {
    I::op(std::declval<typename I::car>(), std::declval<typename I::car>())
  } -> std::convertible_to<typename I::car>;
} && (requires {
  {
    I::unit()
  }
  -> std::convertible_to<typename I::car>;
} || requires {
  {
    I::unit
  }
  -> std::convertible_to<typename I::car>;
});

struct CarrierFoldTypedFit {
  using car = crane::obj;

  struct nat_monoid {
    using car = uint64_t;

    static constexpr uint64_t unit() { return 0; }

    static constexpr uint64_t op(uint64_t n, uint64_t m) { return n + m; }
  };

  static_assert(monoid<nat_monoid>);

  template <monoid MonoidI>
  static typename MonoidI::car msum(const List<typename MonoidI::car> &l) {
    return l.template fold_right<typename MonoidI::car>(MonoidI::op,
                                                        MonoidI::unit());
  }

  static uint64_t sum(const List<uint64_t> &l);
  static inline const uint64_t t = sum(List<uint64_t>::of({1, 2, 3}));
};
