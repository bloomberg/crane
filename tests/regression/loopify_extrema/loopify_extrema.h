#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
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
};

struct LoopifyExtrema {
  static uint64_t maximum(const List<uint64_t> &l);
  static uint64_t minimum(const List<uint64_t> &l);
  static std::pair<uint64_t, uint64_t> minmax(const List<uint64_t> &l);

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &> &&
             std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t max_by(F &&f, const List<uint64_t> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_max_by {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_max_by>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<uint64_t> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
            _result = f(x);
          } else {
            _stack.emplace_back(_after_max_by{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_max_by>(_popped));
        _stack.pop_back();
        uint64_t rest_max = _result;
        uint64_t fx = f(x);
        if (rest_max < fx) {
          _result = fx;
        } else {
          _result = rest_max;
        }
      }
    }
    return _result;
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &> &&
             std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t min_by(F &&f, const List<uint64_t> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_min_by {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_min_by>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<uint64_t> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
            _result = f(x);
          } else {
            _stack.emplace_back(_after_min_by{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_min_by>(_popped));
        _stack.pop_back();
        uint64_t rest_min = _result;
        uint64_t fx = f(x);
        if (fx < rest_min) {
          _result = fx;
        } else {
          _result = rest_min;
        }
      }
    }
    return _result;
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t argmax(F &&f, const List<uint64_t> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_argmax {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_argmax>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<uint64_t> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
            _result = std::move(x);
          } else {
            _stack.emplace_back(_after_argmax{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_argmax>(_popped));
        _stack.pop_back();
        uint64_t rest_best = _result;
        uint64_t fx = f(x);
        uint64_t f_rest = f(rest_best);
        if (f_rest < fx) {
          _result = x;
        } else {
          _result = rest_best;
        }
      }
    }
    return _result;
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t argmin(F &&f, const List<uint64_t> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_argmin {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_argmin>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<uint64_t> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
            _result = std::move(x);
          } else {
            _stack.emplace_back(_after_argmin{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_argmin>(_popped));
        _stack.pop_back();
        uint64_t rest_best = _result;
        uint64_t fx = f(x);
        uint64_t f_rest = f(rest_best);
        if (fx < f_rest) {
          _result = x;
        } else {
          _result = rest_best;
        }
      }
    }
    return _result;
  }

  static uint64_t lex_compare(const List<uint64_t> &l1,
                              const List<uint64_t> &l2);
  static bool all_equal(const List<uint64_t> &l);
  static bool is_sorted(const List<uint64_t> &l);

  template <typename F>
  static bool adjacent_all(F &&p, const List<uint64_t> &l) {
    const List<uint64_t> *cur_l = &l;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
        return true;
      }
      const auto &[y, _] = std::get<List<uint64_t>::Cons>(xs->v());
      if (p(x, y)) {
        cur_l = xs.get();
      } else {
        return false;
      }
    }
    return true;
  }
};
