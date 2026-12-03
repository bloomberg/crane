#pragma once
/// @file
/// Crane bug: a match whose return type is computed from an index,
/// `match t with TNat => nat | _ => unit`, emits `return std::monostate{}` from
/// a `uint64_t` function in the arm the index rules out. The arm is unreachable
/// -- `e : exp TNat` -- but its body is still generated and has to type-check.
/// With two constructors of `ty` the wildcard covers one and the result is
/// right; with a third constructor carrying arguments the wildcard covers two
/// and the `unit` arm is no longer erased.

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

    template <typename P, typename F>
    P ty_rec(P tNat, P tBool, F &&tArr) const {
      return this->template ty_rect<P>(std::move(tNat), std::move(tBool), tArr);
    }

    template <typename P, typename F>
    P ty_rect(P tNat, P tBool, F &&tArr) const {
      const ty *_self = this;

      // _stack holds the calls still to run and the work left after each.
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
          if (std::holds_alternative<TNat>(_self->v())) {
            _result = tNat;
          } else if (std::holds_alternative<TBool>(_self->v())) {
            _result = tBool;
          } else {
            const auto &[t0, t1] = std::get<TArr>(_self->v());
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
          const ty &t1 = *std::get<_after_second_ty_rect>(_popped).t1;
          auto [t0, _, ty_rect_result] =
              std::move(std::get<_after_second_ty_rect>(_popped));
          _stack.pop_back();
          _result =
              tArr(*t0, std::move(ty_rect_result), t1, std::move(_result));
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
      const exp *cur = this;
      while (true) {
        if (std::holds_alternative<ELit>(cur->v())) {
          const auto &[n] = std::get<ELit>(cur->v());
          return n;
        } else if (std::holds_alternative<EB>(cur->v())) {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        } else {
          const auto &[t, x] = std::get<EIf>(cur->v());
          if (std::holds_alternative<ty::TNat>(t.v())) {
            cur = x.get();
          } else {
            throw std::logic_error("unreachable: impossible dependent match "
                                   "branch");
          }
        }
      }
    }
  };

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const bool &>
  static P exp_rect(F &&eLit, G &&eB, H &&eIf, const ty &, const exp &e) {
    if (std::holds_alternative<exp::ELit>(e.v())) {
      const auto &[n] = std::get<exp::ELit>(e.v());
      return eLit(n);
    } else if (std::holds_alternative<exp::EB>(e.v())) {
      const auto &[b] = std::get<exp::EB>(e.v());
      return eB(b);
    } else {
      const auto &[t0, e0] = std::get<exp::EIf>(e.v());
      return eIf(t0, *e0, exp_rect<P>(eLit, eB, eIf, t0, *e0));
    }
  }

  template <typename P, typename F, typename G, typename H>
  static P exp_rec(F &&eLit, G &&eB, H &&eIf, const ty &_x, const exp &e) {
    return exp_rect<P>(eLit, eB, eIf, _x, e);
  }

  static constexpr uint64_t result = 4;
};
