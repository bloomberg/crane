#pragma once
/// @file
/// A local fixpoint polymorphic in a type its enclosing definition does not
/// quantify over is lifted out into a helper of its own, and under
/// `Set Crane Loopify` that helper is loopified like any function. Its
/// recursion has to be planned from the fixpoint it came from: the helper is
/// not a declaration of the program, so a plan of declarations alone does not
/// know it. `len` is tail recursive, `sum_all` is not.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

  template <typename T1> List<T1> concat() const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_concat {
      List<T1> x;
    };

    using _frame = std::variant<_call, _after_concat>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<List<T1>>::Nil>(_self->v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] =
              std::get<typename List<List<T1>>::Cons>(_self->v());
          _stack.emplace_back(_after_concat{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_concat>(_popped));
        _stack.pop_back();
        _result = x.app(std::move(_result));
      }
    }
    return _result;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct LiftedLocalFixLoopify {
  template <typename T1>
  static uint64_t total_length_crane_len(const List<T1> xs,
                                         const uint64_t acc) {
    uint64_t cur_acc = acc;
    const List<T1> *cur_xs = &xs;
    while (const auto *c = std::get_if<typename List<T1>::Cons>(&cur_xs->v())) {
      const auto &[_, t] = *c;
      ++cur_acc;
      cur_xs = t.get();
    }
    return cur_acc;
  }

  static uint64_t total_length(const List<List<uint64_t>> &l);

  template <typename T1, typename F>
    requires std::is_invocable_r_v<uint64_t, F &, T1 &>
  static uint64_t weighted_crane_sum_all(F &&w, const List<T1> xs) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<T1> *xs;
    };

    struct _after_weighted_crane_sum_all {
      T1 x;
    };

    using _frame = std::variant<_call, _after_weighted_crane_sum_all>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&xs});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<T1> &xs = *std::get<_call>(_popped).xs;
        _stack.pop_back();
        if (std::holds_alternative<typename List<T1>::Nil>(xs.v())) {
          _result = 0;
        } else {
          const auto &[x, t] = std::get<typename List<T1>::Cons>(xs.v());
          _stack.emplace_back(_after_weighted_crane_sum_all{x});
          _stack.emplace_back(_call{t.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_weighted_crane_sum_all>(_popped));
        _stack.pop_back();
        _result = w(x) + _result;
      }
    }
    return _result;
  }

  static uint64_t weighted(const List<List<uint64_t>> &l);
};
