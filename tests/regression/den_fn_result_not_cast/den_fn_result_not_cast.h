#pragma once
/// @file
/// Crane bug: calling a function-typed `den t` value after a match has
/// refined `t` does not cast the call's result back.  In `app`, the match
/// on `V (TFun TNat TNat) f` makes `f : nat -> nat`; the generated code
/// casts `f` out of its `std::any` box to a
/// `crane::fn<crane::obj(crane::obj)>` and calls it, and returns the
/// `crane::obj` it yields from a function declared to return `uint64_t`:
/// "no viable conversion from returned value of type 'crane::obj'".

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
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

    template <typename T1, typename F1> T1 ty_rec(T1 f, F1 &&f0) const {
      return this->template ty_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 ty_rect(T1 f, F1 &&f0) const {
      const ty *_self = this;

      // Explicit stack replaces the non-tail recursion of ty_rect: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const ty *_self;
      };

      struct _after_ty_rect_in_TFun {
        std::shared_ptr<ty> a0;
        const ty *a1;
      };

      struct _after_ty_rect_in_TFun_2 {
        std::shared_ptr<ty> a0;
        const ty *a1;
        T1 _tmp2;
      };

      using _frame =
          std::variant<_call, _after_ty_rect_in_TFun, _after_ty_rect_in_TFun_2>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const ty *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ty::TNat>(_sv.v())) {
            _result = f;
          } else {
            const auto &[a0, a1] = std::get<typename ty::TFun>(_sv.v());
            _stack.emplace_back(_after_ty_rect_in_TFun{a0, crane_raw(a1)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_ty_rect_in_TFun>(_popped)) {
          auto _f = std::move(std::get<_after_ty_rect_in_TFun>(_popped));
          _stack.pop_back();
          std::shared_ptr<ty> a0 = std::move(_f.a0);
          const ty &a1 = *_f.a1;
          _stack.emplace_back(
              _after_ty_rect_in_TFun_2{std::move(a0), &a1, std::move(_result)});
          _stack.emplace_back(_call{_f.a1});
        } else {
          auto _f = std::move(std::get<_after_ty_rect_in_TFun_2>(_popped));
          _stack.pop_back();
          std::shared_ptr<ty> a0 = std::move(_f.a0);
          const ty &a1 = *_f.a1;
          _result = f0(*a0, std::move(_f._tmp2), a1, std::move(_result));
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
      const auto &[t0, a1] = *this;
      if (std::holds_alternative<typename ty::TNat>(t0.v())) {
        return 0;
      } else {
        const auto &[a00, a10] = std::get<typename ty::TFun>(t0.v());
        auto &&_sv = *a00;
        if (std::holds_alternative<typename ty::TNat>(_sv.v())) {
          auto &&_sv = *a10;
          if (std::holds_alternative<typename ty::TNat>(_sv.v())) {
            return crane::any_cast<uint64_t>(
                crane::any_cast<crane::fn<crane::obj(crane::obj)>>(a1)(n));
          } else {
            return 0;
          }
        } else {
          return 0;
        }
      }
    }
  };

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const ty &, const den &>
  static T1 val_rect(F0 &&f, const val &v) {
    const auto &[t0, a1] = v;
    return f(t0, a1);
  }

  template <typename T1, typename F0> static T1 val_rec(F0 &&f, const val &v) {
    return val_rect<T1>(f, v);
  }

  static inline const uint64_t result =
      val::V_(ty::tfun(ty::tnat(), ty::tnat()),
              crane_erase_fn([](uint64_t x) { return (x + 1); }))
          .app(UINT64_C(4)) +
      val::V_(ty::tfun(ty::tnat(), ty::tnat()),
              crane_erase_fn([](uint64_t x) { return x * 2; }))
          .app(UINT64_C(4));
};
