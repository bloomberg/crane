#pragma once
/// @file
/// Under `Loopify`, the first of two recursive calls is under an `if`, and a
/// list field is read both beside it and after the second call. The code after
/// the `if` is written once per branch: where the first frame restored the
/// field the second takes it by move, and where the field is still the
/// argument's it is copied. Expected: extracts under `CRANE_CHECK_IR`; `t = 2`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat {
  static bool even(uint64_t n);
};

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

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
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

struct LoopifyConditionalCallFrameSave {
  struct d {
    // TYPES
    struct K {};

    struct L {
      std::shared_ptr<d> a0;
      std::shared_ptr<d> a1;
      std::shared_ptr<List<d>> a2;
    };

    using variant_t = std::variant<K, L>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K _v) : v_(_v) {}

    explicit d(L _v) : v_(std::move(_v)) {}

    static d k() { return d(K{}); }

    static d l(crane::shared_child_slot<d> a0, crane::shared_child_slot<d> a1,
               List<d> a2) {
      return d(
          L{a0.take(), a1.take(), std::make_shared<List<d>>(std::move(a2))});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<K>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<d>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<L>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a2.get();
            while (std::holds_alternative<List<d>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<d>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<d>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a2.reset();
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
      }
    }

    d(const d &) = default;
    d &operator=(const d &) = default;
    d(d &&) = default;
    d &operator=(d &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F> static P d_rect(P k, F &&l, const d &d0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const d *d0;
    };

    struct _after_first_d_rect {
      std::shared_ptr<d> d1;
      const d *d2;
      std::shared_ptr<List<d>> l0;
    };

    struct _after_second_d_rect {
      std::shared_ptr<d> d1;
      const d *d2;
      std::shared_ptr<List<d>> l0;
      P d_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_d_rect, _after_second_d_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&d0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const d &d0 = *std::get<_call>(_popped).d0;
        _stack.pop_back();
        if (std::holds_alternative<d::K>(d0.v())) {
          _result = k;
        } else {
          const auto &[d1, d2, l0] = std::get<d::L>(d0.v());
          _stack.emplace_back(_after_first_d_rect{d1, d2.get(), l0});
          _stack.emplace_back(_call{d1.get()});
        }
      } else if (std::holds_alternative<_after_first_d_rect>(_popped)) {
        const d &d2 = *std::get<_after_first_d_rect>(_popped).d2;
        auto [d1, _, l0] = std::move(std::get<_after_first_d_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_d_rect{
            std::move(d1), &d2, std::move(l0), std::move(_result)});
        _stack.emplace_back(_call{&d2});
      } else {
        const d &d2 = *std::get<_after_second_d_rect>(_popped).d2;
        auto [d1, _, l0, d_rect_result] =
            std::move(std::get<_after_second_d_rect>(_popped));
        _stack.pop_back();
        _result = l(*d1, std::move(d_rect_result), d2, std::move(_result), *l0);
      }
    }
    return _result;
  }

  template <typename P, typename F> static P d_rec(P k, F &&l, const d &d0) {
    return d_rect<P>(std::move(k), l, d0);
  }

  static List<d> f(const d &t0, uint64_t n);
  static inline const uint64_t t = []() {
    List<d> y = List<d>::cons(d::k(), List<d>::nil());
    return y.app(y);
  }().length();
};
