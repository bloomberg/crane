#pragma once
/// @file
/// A loopified method whose recursive calls pass its receiver back unchanged.
/// `wlast` becomes a method of `wrap` taking only `n`: its loop varies `n`
/// alone, so no copy of the receiver is made, and the body reads the receiver
/// as it was on entry. It used to read it through a `_self` pointer nothing
/// declared.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct MethodInvariantReceiver {
  /// A second inductive in the module is what makes
  /// MethodInvariantReceiver::wlast methodifiable.
  struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      uint64_t a0;
      std::shared_ptr<lst> a1;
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

    static lst nil() { return lst(Nil{}); }

    static lst cons(uint64_t a0, crane::shared_child_slot<lst> a1) {
      return lst(Cons{a0, a1.take()});
    }

    // MANIPULATORS
    ~lst() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<lst> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<lst> _cur = _next(v_mut());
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

    template <typename P, typename F1> P lst_rec(P f, F1 &&f0) const {
      return this->template lst_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P lst_rect(P f, F1 &&f0) const {
      const lst *_self = this;

      // Explicit stack for the non-tail recursion of lst_rect.
      struct _call {
        const lst *_self;
      };

      struct _after_lst_rect {
        uint64_t n;
        std::shared_ptr<lst> l0;
      };

      using _frame = std::variant<_call, _after_lst_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<lst::Nil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[n, l0] = std::get<lst::Cons>(_sv.v());
            _stack.emplace_back(_after_lst_rect{n, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [n, l0] = std::move(std::get<_after_lst_rect>(_popped));
          _stack.pop_back();
          _result = f0(n, *l0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct wrap {
    // TYPES
    struct W {
      lst a0;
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

    static wrap w(lst a0) { return wrap(W{std::move(a0)}); }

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

    uint64_t wdepth() const {
      // Loop replaces the recursion; _pending counts the calls still to finish.
      std::size_t _pending = 0;
      const wrap *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<wrap::W>(_sv.v())) {
          uint64_t _result = 0;
          while (_pending != 0) {
            ++_result;
            --_pending;
          }
          return _result;
        } else {
          const auto &[x] = std::get<wrap::WW>(_sv.v());
          ++_pending;
          cur = x.get();
        }
      }
    }

    wrap wraps(uint64_t n) const {
      const wrap *_self = this;
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<wrap> _root{};
      std::shared_ptr<wrap> *_write = nullptr;
      while (n != 0) {
        auto _cell = wrap::WW(nullptr);
        wrap &_node =
            _write ? *(*_write = std::make_shared<wrap>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<wrap::WW>(_node.v_mut()).a0;
        --n;
        continue;
      }
      auto _value = *_self;
      (_write ? *(*_write = std::make_shared<wrap>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    wrap wlast(uint64_t n) const {
      const wrap *_self = this;
      // Tail recursion as a loop.
      while (n != 0) {
        --n;
      }
      return *_self;
    }

    template <typename P, typename F0, typename F1>
    P wrap_rec(F0 &&f, F1 &&f0) const {
      return this->template wrap_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const lst &>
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
            const auto &[l] = std::get<wrap::W>(_sv.v());
            _result = f(l);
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

  static inline const uint64_t deep =
      wrap::w(lst::nil()).wraps(UINT64_C(3)).wlast(UINT64_C(100000)).wdepth();
};
