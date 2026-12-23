#pragma once
/// @file
/// The recursor of `w`, a parametric type with a field that is a function into
/// `w` itself, is a member function: under `CRANE_CHECK_IR` a binder of it and
/// its plan's agree, whether or not its variables are named. Found by
/// cranefuzz. Expected: extracts; `t = 6`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct ParametricFunctionFieldBinderType {
  struct e {
    // TYPES
    struct E0 {};

    struct F {
      std::shared_ptr<e> a0;
    };

    using variant_t = std::variant<E0, F>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(E0 _v) : v_(_v) {}

    explicit e(F _v) : v_(std::move(_v)) {}

    static e e0() { return e(E0{}); }

    static e f(crane::shared_child_slot<e> a0) { return e(F{a0.take()}); }

    // MANIPULATORS
    ~e() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<e> {
        if (auto *_alt = std::get_if<F>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<e> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    e(const e &) = default;
    e &operator=(const e &) = default;
    e(e &&) = default;
    e &operator=(e &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename G> P e_rec(P e0, G &&f) const {
      return this->template e_rect<P>(std::move(e0), f);
    }

    template <typename P, typename G> P e_rect(P e0, G &&f) const {
      const e *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const e *_self;
      };

      struct _after_e_rect {
        std::shared_ptr<e> e2;
      };

      using _frame = std::variant<_call, _after_e_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<E0>(_self->v())) {
            _result = e0;
          } else {
            const auto &[e2] = std::get<F>(_self->v());
            _stack.emplace_back(_after_e_rect{e2});
            _stack.emplace_back(_call{e2.get()});
          }
        } else {
          auto [e2] = std::move(std::get<_after_e_rect>(_popped));
          _stack.pop_back();
          _result = f(*e2, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename A> struct w {
    // TYPES
    struct Stop {
      A a0;
    };

    struct Ask {
      uint64_t a0;
      crane::fn<w<A>(uint64_t)> a1;
    };

    using variant_t = std::variant<Stop, Ask>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    w() {}

    explicit w(Stop _v) : v_(std::move(_v)) {}

    explicit w(Ask _v) : v_(std::move(_v)) {}

    static w<A> stop(A a0) { return w<A>(Stop{std::move(a0)}); }

    static w<A> ask(uint64_t a0, crane::fn<w<A>(uint64_t)> a1) {
      return w<A>(Ask{a0, std::move(a1)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F, typename G>
    T1 w_rec(F &&stop, G &&ask) const {
      return this->template w_rect<T1>(stop, ask);
    }

    template <typename T1>
    T1 w_rect(const crane::fn<T1(A)> &stop,
              const crane::fn<T1(uint64_t, crane::fn<w<A>(uint64_t)>,
                                 crane::fn<T1(uint64_t)>)> &ask) const {
      if (std::holds_alternative<Stop>(this->v())) {
        const auto &[a] = std::get<Stop>(this->v());
        return stop(a);
      } else {
        const auto &[n, w1] = std::get<Ask>(this->v());
        return ask(n, w1, [=, ask = ask, stop = stop, w1 = w1](uint64_t x) {
          return w1(x).template w_rect<T1>(stop, ask);
        });
      }
    }
  };

  static uint64_t run(const List<uint64_t> &l, const w<uint64_t> &t0);
  static inline const uint64_t t = run(
      List<uint64_t>::cons(3, List<uint64_t>::nil()),
      w<uint64_t>::ask(2, [](uint64_t x) { return w<uint64_t>::stop(x + 1); }));
};
