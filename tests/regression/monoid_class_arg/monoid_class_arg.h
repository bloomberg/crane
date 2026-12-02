#pragma once
/// @file
/// A parameterised typeclass instance reached through a generic function. The
/// instance is passed as a dictionary, but is emitted as a template
/// instantiation in expression position, which is not an expression.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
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
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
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

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

template <typename I, typename A>
concept Monoid = requires {
  { I::unit_() } -> std::convertible_to<A>;
  { I::op(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<A>;
};

struct MonoidClassArg {
  struct MNat {
    constexpr static uint64_t unit_() { return 0; }

    constexpr static uint64_t op(uint64_t a0, uint64_t a1) { return a0 + a1; }
  };

  static_assert(Monoid<MNat, uint64_t>);

  template <typename T1> struct MList {
    static List<T1> unit_() { return List<T1>::nil(); }

    static List<T1> op(List<T1> a0, List<T1> a1) {
      return a0.app(std::move(a1));
    }
  };

  template <typename MonoidI, typename MonoidI0, typename T1, typename T2>
    requires Monoid<MonoidI, T1> && Monoid<MonoidI0, T2>
  struct MPair {
    static std::pair<T1, T2> unit_() {
      return std::make_pair(MonoidI::unit_(), MonoidI0::unit_());
    }

    static std::pair<T1, T2> op(std::pair<T1, T2> p, std::pair<T1, T2> q) {
      return std::make_pair(
          MonoidI::op(std::move(p.first), std::move(q.first)),
          MonoidI0::op(std::move(p.second), std::move(q.second)));
    }
  };

  template <typename MonoidI, typename A>
    requires Monoid<MonoidI, A>
  static A mconcat(const List<A> &l) {
    return l.template fold_right<A>(MonoidI::op, MonoidI::unit_());
  }

  static inline const uint64_t run =
      mconcat<MNat, uint64_t>(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil())))) +
      mconcat<MList<uint64_t>, List<uint64_t>>(List<List<uint64_t>>::cons(
          List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil()),
          List<List<uint64_t>>::cons(
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil())),
              List<List<uint64_t>>::nil())))
          .length() +
      mconcat<MPair<MNat, MList<uint64_t>, uint64_t, List<uint64_t>>,
              std::pair<uint64_t, List<uint64_t>>>(
          List<std::pair<uint64_t, List<uint64_t>>>::cons(
              std::make_pair(
                  UINT64_C(1),
                  List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil())),
              List<std::pair<uint64_t, List<uint64_t>>>::cons(
                  std::make_pair(
                      UINT64_C(2),
                      List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
                  List<std::pair<uint64_t, List<uint64_t>>>::nil())))
          .first;
};
