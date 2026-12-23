#pragma once
/// @file
/// `f`, a member function of `d` that calls itself in tail position, returns a
/// `d (d A)`, `d<d<A>>`: its self-call is the loop's next turn, under
/// `CRANE_CHECK_IR` too. Found by cranefuzz (FZ_ADT). Expected: extracts;
/// `t = 1`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct MethodLoopNestedTypeControlIr {
  template <typename A> struct e {
    // TYPES
    struct E0 {};

    struct F {
      std::shared_ptr<e<A>> a0;
      A a1;
      std::shared_ptr<e<A>> a2;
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

    static e<A> e0() { return e<A>(E0{}); }

    static e<A> f(crane::shared_child_slot<e<A>> a0, A a1,
                  crane::shared_child_slot<e<A>> a2) {
      return e<A>(F{a0.take(), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~e() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<E0>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<F>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<e<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<F>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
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

    e(const e &) = default;
    e &operator=(const e &) = default;
    e(e &&) = default;
    e &operator=(e &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename G> T1 e_rec(T1 e0, G &&f0) const {
      return this->template e_rect<T1>(std::move(e0), f0);
    }

    template <typename T1, typename G> T1 e_rect(T1 e0, G &&f0) const {
      const e<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const e<A> *_self;
      };

      struct _after_first_e_rect {
        std::shared_ptr<e<A>> e2;
        A a;
        const e<A> *e3;
      };

      struct _after_second_e_rect {
        std::shared_ptr<e<A>> e2;
        A a;
        const e<A> *e3;
        T1 e_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_e_rect, _after_second_e_rect>;
      T1 _result{};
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
            const auto &[e2, a, e3] = std::get<F>(_self->v());
            _stack.emplace_back(_after_first_e_rect{e2, a, e3.get()});
            _stack.emplace_back(_call{e2.get()});
          }
        } else if (std::holds_alternative<_after_first_e_rect>(_popped)) {
          auto [e2, a, e3_ptr] =
              std::move(std::get<_after_first_e_rect>(_popped));
          _stack.pop_back();
          const e<A> &e3 = *e3_ptr;
          _stack.emplace_back(_after_second_e_rect{std::move(e2), std::move(a),
                                                   &e3, std::move(_result)});
          _stack.emplace_back(_call{e3_ptr});
        } else {
          const e<A> &e3 = *std::get<_after_second_e_rect>(_popped).e3;
          auto [e2, a, _, e_rect_result] =
              std::move(std::get<_after_second_e_rect>(_popped));
          _stack.pop_back();
          _result =
              f0(*e2, std::move(e_rect_result), a, e3, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename A> struct d {
    // TYPES
    struct K0 {};

    struct K1 {
      std::shared_ptr<d<A>> a0;
    };

    using variant_t = std::variant<K0, K1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K0 _v) : v_(_v) {}

    explicit d(K1 _v) : v_(std::move(_v)) {}

    static d<A> k0() { return d<A>(K0{}); }

    static d<A> k1(crane::shared_child_slot<d<A>> a0) {
      return d<A>(K1{a0.take()});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<d<A>> {
        if (auto *_alt = std::get_if<K1>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<d<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    d(const d &) = default;
    d &operator=(const d &) = default;
    d(d &&) = default;
    d &operator=(d &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    d<d<A>> f(const d<uint64_t> &) const {
      const d<A> *cur = this;
      while (const auto *k = std::get_if<K1>(&cur->v())) {
        const auto &[q] = *k;
        cur = q.get();
      }
      return d<d<A>>::k0();
    }

    template <typename T1, typename F> T1 d_rec(T1 k0, F &&k1) const {
      return this->template d_rect<T1>(std::move(k0), k1);
    }

    template <typename T1, typename F> T1 d_rect(T1 k0, F &&k1) const {
      const d<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d<A> *_self;
      };

      struct _after_d_rect {
        std::shared_ptr<d<A>> d1;
      };

      using _frame = std::variant<_call, _after_d_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<K0>(_self->v())) {
            _result = k0;
          } else {
            const auto &[d1] = std::get<K1>(_self->v());
            _stack.emplace_back(_after_d_rect{d1});
            _stack.emplace_back(_call{d1.get()});
          }
        } else {
          auto [d1] = std::move(std::get<_after_d_rect>(_popped));
          _stack.pop_back();
          _result = k1(*d1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static constexpr uint64_t t = 1;
};
