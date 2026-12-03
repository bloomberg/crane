#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct MethodifiedMemberNameClash {
  struct other {
    // TYPES
    struct O1 {};

    struct O2 {
      std::shared_ptr<other> a0;
    };

    using variant_t = std::variant<O1, O2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    other() {}

    explicit other(O1 _v) : v_(_v) {}

    explicit other(O2 _v) : v_(std::move(_v)) {}

    static other o1() { return other(O1{}); }

    static other o2(crane::shared_child_slot<other> a0) {
      return other(O2{a0.take()});
    }

    // MANIPULATORS
    ~other() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<other> {
        if (auto *_alt = std::get_if<O2>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<other> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    other(const other &) = default;
    other &operator=(const other &) = default;
    other(other &&) = default;
    other &operator=(other &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F> P other_rec(P o1, F &&o2) const {
      return this->template other_rect<P>(std::move(o1), o2);
    }

    template <typename P, typename F> P other_rect(P o1, F &&o2) const {
      const other *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const other *_self;
      };

      struct _after_other_rect {
        std::shared_ptr<other> o0;
      };

      using _frame = std::variant<_call, _after_other_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<O1>(_self->v())) {
            _result = o1;
          } else {
            const auto &[o0] = std::get<O2>(_self->v());
            _stack.emplace_back(_after_other_rect{o0});
            _stack.emplace_back(_call{o0.get()});
          }
        } else {
          auto [o0] = std::move(std::get<_after_other_rect>(_popped));
          _stack.pop_back();
          _result = o2(*o0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct wrap {
    // TYPES
    struct W {
      other a0;
    };

    struct WW {
      std::shared_ptr<wrap> a0;
    };

    using variant_t = std::variant<W, WW>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    wrap() {}

    explicit wrap(W _v) : v_(std::move(_v)) {}

    explicit wrap(WW _v) : v_(std::move(_v)) {}

    static wrap w(other a0) { return wrap(W{std::move(a0)}); }

    static wrap ww(crane::shared_child_slot<wrap> a0) {
      return wrap(WW{a0.take()});
    }

    // MANIPULATORS
    ~wrap() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<wrap> {
        if (auto *_alt = std::get_if<WW>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<wrap> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    wrap(const wrap &) = default;
    wrap &operator=(const wrap &) = default;
    wrap(wrap &&) = default;
    wrap &operator=(wrap &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t variant_t0() const { return 1; }

    uint64_t v0() const { return 0; }

    template <typename P, typename F, typename G>
    P wrap_rec(F &&w, G &&wW) const {
      return this->template wrap_rect<P>(w, wW);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const other &>
    P wrap_rect(F &&w, G &&wW) const {
      const wrap *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const wrap *_self;
      };

      struct _after_wrap_rect {
        std::shared_ptr<wrap> w1;
      };

      using _frame = std::variant<_call, _after_wrap_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<W>(_self->v())) {
            const auto &[o] = std::get<W>(_self->v());
            _result = w(o);
          } else {
            const auto &[w1] = std::get<WW>(_self->v());
            _stack.emplace_back(_after_wrap_rect{w1});
            _stack.emplace_back(_call{w1.get()});
          }
        } else {
          auto [w1] = std::move(std::get<_after_wrap_rect>(_popped));
          _stack.pop_back();
          _result = wW(*w1, std::move(_result));
        }
      }
      return _result;
    }
  };
};
