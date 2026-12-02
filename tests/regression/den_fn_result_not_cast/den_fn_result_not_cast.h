#pragma once
/// @file
/// Crane bug: calling a function-typed `den t` value after a match has refined
/// `t` does not cast the call's result back. In `app`, the match on
/// `V (TFun TNat TNat) f` makes `f : nat -> nat`; the generated code casts `f`
/// out of its `std::any` box to a `crane::fn<crane::obj(crane::obj)>` and calls
/// it, and returns the `crane::obj` it yields from a function declared to
/// return `uint64_t`: "no viable conversion from returned value of type
/// 'crane::obj'".

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct DenFnResultNotCast {
  struct ty {
    // TYPES
    struct TNat {};

    struct TFun {
      std::shared_ptr<ty> a0;
      std::shared_ptr<ty> a1;
    };

    using variant_t = std::variant<TNat, TFun>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ty() {}

    explicit ty(TNat _v) : v_(_v) {}

    explicit ty(TFun _v) : v_(std::move(_v)) {}

    static ty tnat() { return ty(TNat{}); }

    static ty tfun(crane::shared_child_slot<ty> a0,
                   crane::shared_child_slot<ty> a1) {
      return ty(TFun{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~ty() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<TNat>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<TFun>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ty>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<TFun>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    ty(const ty &) = default;
    ty &operator=(const ty &) = default;
    ty(ty &&) = default;
    ty &operator=(ty &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F1> P ty_rec(P f, F1 &&f0) const {
      return this->template ty_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P ty_rect(P f, F1 &&f0) const {
      const ty *_self = this;

      // Explicit stack for the non-tail recursion of ty_rect.
      struct _call {
        const ty *_self;
      };

      struct _after_first_ty_rect {
        std::shared_ptr<ty> t0;
        const ty *t1;
      };

      struct _after_second_ty_rect {
        std::shared_ptr<ty> t0;
        const ty *t1;
        P ty_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_ty_rect, _after_second_ty_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<ty::TNat>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, t1] = std::get<ty::TFun>(_sv.v());
            _stack.emplace_back(_after_first_ty_rect{t0, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_ty_rect>(_popped)) {
          auto [t0, t1_ptr] =
              std::move(std::get<_after_first_ty_rect>(_popped));
          _stack.pop_back();
          const ty &t1 = *t1_ptr;
          _stack.emplace_back(
              _after_second_ty_rect{std::move(t0), &t1, std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          auto [t0, t1_ptr, ty_rect_result] =
              std::move(std::get<_after_second_ty_rect>(_popped));
          _stack.pop_back();
          const ty &t1 = *t1_ptr;
          _result = f0(*t0, std::move(ty_rect_result), t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  using den = crane::obj;

  struct val {
    // DATA
    ty t;
    den a1;

    // ACCESSORS
    val clone() const { return {t, a1}; }

    // CREATORS
    static val V_(ty t, den a1) { return {std::move(t), std::move(a1)}; }

    uint64_t app(uint64_t n) const {
      const auto &[t, f] = *this;
      if (std::holds_alternative<ty::TNat>(t.v())) {
        return 0;
      } else {
        const auto &[t0, t1] = std::get<ty::TFun>(t.v());
        auto &&_sv = *t0;
        if (std::holds_alternative<ty::TNat>(_sv.v())) {
          auto &&_sv = *t1;
          if (std::holds_alternative<ty::TNat>(_sv.v())) {
            return crane::any_cast<uint64_t>(
                crane::any_cast<crane::fn<crane::obj(crane::obj)>>(f)(n));
          } else {
            return 0;
          }
        } else {
          return 0;
        }
      }
    }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const ty &, const den &>
  static P val_rect(F0 &&f, const val &v) {
    const auto &[t, d] = v;
    return f(t, d);
  }

  template <typename P, typename F0> static P val_rec(F0 &&f, const val &v) {
    return val_rect<P>(f, v);
  }

  static inline const uint64_t result =
      val::V_(ty::tfun(ty::tnat(), ty::tnat()),
              crane_erase_fn([](uint64_t x) { return x + 1; }))
          .app(UINT64_C(4)) +
      val::V_(ty::tfun(ty::tnat(), ty::tnat()),
              crane_erase_fn([](uint64_t x) { return x * 2; }))
          .app(UINT64_C(4));
};
