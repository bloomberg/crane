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

    template <typename P, typename F1> P other_rec(P f, F1 &&f0) const {
      return this->template other_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P other_rect(P f, F1 &&f0) const {
      const other *_self = this;

      // Explicit stack for the non-tail recursion of other_rect.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<other::O1>(_sv.v())) {
            _result = f;
          } else {
            const auto &[o0] = std::get<other::O2>(_sv.v());
            _stack.emplace_back(_after_other_rect{o0});
            _stack.emplace_back(_call{o0.get()});
          }
        } else {
          auto [o0] = std::move(std::get<_after_other_rect>(_popped));
          _stack.pop_back();
          _result = f0(*o0, std::move(_result));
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

    template <typename P, typename F0, typename F1>
    P wrap_rec(F0 &&f, F1 &&f0) const {
      return this->template wrap_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const other &>
    P wrap_rect(F0 &&f, F1 &&f0) const {
      const wrap *_self = this;

      // Explicit stack for the non-tail recursion of wrap_rect.
      struct _call {
        const wrap *_self;
      };

      struct _after_wrap_rect {
        std::shared_ptr<wrap> w0;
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
          auto &&_sv = *_self;
          if (std::holds_alternative<wrap::W>(_sv.v())) {
            const auto &[o] = std::get<wrap::W>(_sv.v());
            _result = f(o);
          } else {
            const auto &[w0] = std::get<wrap::WW>(_sv.v());
            _stack.emplace_back(_after_wrap_rect{w0});
            _stack.emplace_back(_call{w0.get()});
          }
        } else {
          auto [w0] = std::move(std::get<_after_wrap_rect>(_popped));
          _stack.pop_back();
          _result = f0(*w0, std::move(_result));
        }
      }
      return _result;
    }
  };
};
