#pragma once
/// @file
/// Crane bug: a match whose return type is computed from an index,
/// `match t with TNat => nat | _ => unit`, emits `return std::monostate{}`
/// from a `uint64_t` function in the arm the index rules out.  The arm is
/// unreachable -- `e : exp TNat` -- but its body is still generated and has
/// to type-check.  With two constructors of `ty` the wildcard covers one and
/// the result is right; with a third constructor carrying arguments the
/// wildcard covers two and the `unit` arm is no longer erased.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct DepMatchWildcardUnitArm {
  struct ty {
    // TYPES
    struct TNat {};

    struct TBool {};

    struct TArr {
      std::shared_ptr<ty> a0;
      std::shared_ptr<ty> a1;
    };

    using variant_t = std::variant<TNat, TBool, TArr>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ty() {}

    explicit ty(TNat _v) : v_(_v) {}

    explicit ty(TBool _v) : v_(_v) {}

    explicit ty(TArr _v) : v_(std::move(_v)) {}

    static ty tnat() { return ty(TNat{}); }

    static ty tbool() { return ty(TBool{}); }

    static ty tarr(crane::shared_child_slot<ty> a0,
                   crane::shared_child_slot<ty> a1) {
      return ty(TArr{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~ty() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<TNat>(v_mut())) {
        return;
      }
      if (std::holds_alternative<TBool>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<TArr>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ty>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<TArr>(&_v)) {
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

    template <typename T1, typename F2> T1 ty_rec(T1 f, T1 f0, F2 &&f1) const {
      return this->template ty_rect<T1>(std::move(f), std::move(f0), f1);
    }

    template <typename T1, typename F2> T1 ty_rect(T1 f, T1 f0, F2 &&f1) const {
      const ty *_self = this;

      // Explicit stack replaces the non-tail recursion of ty_rect: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const ty *_self;
      };

      struct _after_ty_rect_in_TArr {
        std::shared_ptr<ty> a0;
        const ty *a1;
      };

      struct _after_ty_rect_in_TArr_2 {
        std::shared_ptr<ty> a0;
        const ty *a1;
        T1 _tmp2;
      };

      using _frame =
          std::variant<_call, _after_ty_rect_in_TArr, _after_ty_rect_in_TArr_2>;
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
          } else if (std::holds_alternative<typename ty::TBool>(_sv.v())) {
            _result = f0;
          } else {
            const auto &[a0, a1] = std::get<typename ty::TArr>(_sv.v());
            _stack.emplace_back(_after_ty_rect_in_TArr{a0, crane_raw(a1)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_ty_rect_in_TArr>(_popped)) {
          auto _f = std::move(std::get<_after_ty_rect_in_TArr>(_popped));
          _stack.pop_back();
          std::shared_ptr<ty> a0 = std::move(_f.a0);
          const ty &a1 = *_f.a1;
          _stack.emplace_back(
              _after_ty_rect_in_TArr_2{std::move(a0), &a1, std::move(_result)});
          _stack.emplace_back(_call{_f.a1});
        } else {
          auto _f = std::move(std::get<_after_ty_rect_in_TArr_2>(_popped));
          _stack.pop_back();
          std::shared_ptr<ty> a0 = std::move(_f.a0);
          const ty &a1 = *_f.a1;
          _result = f1(*a0, std::move(_f._tmp2), a1, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct exp {
    // TYPES
    struct ELit {
      uint64_t a0;
    };

    struct EB {
      bool a0;
    };

    struct EIf {
      ty t;
      std::shared_ptr<exp> a1;
    };

    using variant_t = std::variant<ELit, EB, EIf>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    exp() {}

    explicit exp(ELit _v) : v_(std::move(_v)) {}

    explicit exp(EB _v) : v_(std::move(_v)) {}

    explicit exp(EIf _v) : v_(std::move(_v)) {}

    static exp elit(uint64_t a0) { return exp(ELit{a0}); }

    static exp eb(bool a0) { return exp(EB{a0}); }

    static exp eif(ty t, crane::shared_child_slot<exp> a1) {
      return exp(EIf{std::move(t), a1.take()});
    }

    // MANIPULATORS
    ~exp() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<exp> {
        if (auto *_alt = std::get_if<EIf>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<exp> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    exp(const exp &) = default;
    exp &operator=(const exp &) = default;
    exp(exp &&) = default;
    exp &operator=(exp &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t evn() const {
      // Loop replaces the tail recursion: each recursive call updates the loop
      // variables.
      const exp *_loop_self = this;
      while (true) {
        auto &&_sv = *_loop_self;
        if (std::holds_alternative<typename exp::ELit>(_sv.v())) {
          const auto &[a0] = std::get<typename exp::ELit>(_sv.v());
          return a0;
        } else if (std::holds_alternative<typename exp::EB>(_sv.v())) {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        } else {
          const auto &[t0, a1] = std::get<typename exp::EIf>(_sv.v());
          if (std::holds_alternative<typename ty::TNat>(t0.v())) {
            _loop_self = crane_raw(a1);
          } else {
            throw std::logic_error("unreachable: impossible dependent match "
                                   "branch");
          }
        }
      }
    }
  };

  template <typename T1, typename F0, typename F1, typename F2>
    requires std::is_invocable_r_v<T1, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<T1, F1 &, const bool &>
  static T1 exp_rect(F0 &&f, F1 &&f0, F2 &&f1, const ty &, const exp &e) {
    if (std::holds_alternative<typename exp::ELit>(e.v())) {
      const auto &[a0] = std::get<typename exp::ELit>(e.v());
      return f(a0);
    } else if (std::holds_alternative<typename exp::EB>(e.v())) {
      const auto &[a0] = std::get<typename exp::EB>(e.v());
      return f0(a0);
    } else {
      const auto &[t0, a1] = std::get<typename exp::EIf>(e.v());
      return f1(t0, *a1, exp_rect<T1>(f, f0, f1, t0, *a1));
    }
  }

  template <typename T1, typename F0, typename F1, typename F2>
  static T1 exp_rec(F0 &&f, F1 &&f0, F2 &&f1, const ty &_x, const exp &e) {
    return exp_rect<T1>(f, f0, f1, _x, e);
  }

  static inline const uint64_t result =
      exp::eif(ty::tnat(), exp::elit(UINT64_C(4))).evn();
};
