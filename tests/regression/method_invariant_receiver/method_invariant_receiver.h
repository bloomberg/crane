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
  /// `MethodInvariantReceiver::wlast` methodifiable.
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

    template <typename P, typename F> P lst_rec(P nil, F &&cons) const {
      return this->template lst_rect<P>(std::move(nil), cons);
    }

    template <typename P, typename F> P lst_rect(P nil, F &&cons) const {
      const lst *_self = this;

      // _stack holds the calls still to run and the work left after each.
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
          if (std::holds_alternative<Nil>(_self->v())) {
            _result = nil;
          } else {
            const auto &[n, l0] = std::get<Cons>(_self->v());
            _stack.emplace_back(_after_lst_rect{n, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [n, l0] = std::move(std::get<_after_lst_rect>(_popped));
          _stack.pop_back();
          _result = cons(n, *l0, std::move(_result));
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
      std::size_t _pending = 0;
      const wrap *cur = this;
      while (const auto *w = std::get_if<WW>(&cur->v())) {
        const auto &[x] = *w;
        ++_pending;
        cur = x.get();
      }
      return _pending;
    }

    wrap wraps(uint64_t n) const {
      const wrap *_self = this;
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<wrap> _root{};
      std::shared_ptr<wrap> *_write = nullptr;
      while (n != 0) {
        auto _cell = WW(nullptr);
        wrap &_node =
            _write ? *(*_write = std::make_shared<wrap>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<WW>(_node.v_mut()).a0;
        --n;
      }
      auto _value = *_self;
      (_write ? *(*_write = std::make_shared<wrap>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    wrap wlast(uint64_t n) const {
      const wrap *_self = this;
      while (n != 0) {
        --n;
      }
      return *_self;
    }

    template <typename P, typename F, typename G>
    P wrap_rec(F &&w, G &&wW) const {
      return this->template wrap_rect<P>(w, wW);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const lst &>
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
            const auto &[l] = std::get<W>(_self->v());
            _result = w(l);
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

  static inline const uint64_t deep =
      wrap::ww(wrap::ww(wrap::ww(wrap::w(lst::nil())))).wlast(100000).wdepth();
};
