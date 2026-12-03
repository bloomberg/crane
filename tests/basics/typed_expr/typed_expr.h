#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

enum class Ty { TNAT, TBOOL };

struct Expr {
  // TYPES
  struct ENat {
    uint64_t a0;
  };

  struct EBool {
    bool a0;
  };

  struct EAdd {
    std::shared_ptr<Expr> a0;
    std::shared_ptr<Expr> a1;
  };

  struct EEq {
    std::shared_ptr<Expr> a0;
    std::shared_ptr<Expr> a1;
  };

  struct EIf {
    Ty t;
    std::shared_ptr<Expr> a1;
    std::shared_ptr<Expr> a2;
    std::shared_ptr<Expr> a3;
  };

  using variant_t = std::variant<ENat, EBool, EAdd, EEq, EIf>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Expr() {}

  explicit Expr(ENat _v) : v_(std::move(_v)) {}

  explicit Expr(EBool _v) : v_(std::move(_v)) {}

  explicit Expr(EAdd _v) : v_(std::move(_v)) {}

  explicit Expr(EEq _v) : v_(std::move(_v)) {}

  explicit Expr(EIf _v) : v_(std::move(_v)) {}

  static Expr enat(uint64_t a0) { return Expr(ENat{a0}); }

  static Expr ebool(bool a0) { return Expr(EBool{a0}); }

  static Expr eadd(crane::shared_child_slot<Expr> a0,
                   crane::shared_child_slot<Expr> a1) {
    return Expr(EAdd{a0.take(), a1.take()});
  }

  static Expr eeq(crane::shared_child_slot<Expr> a0,
                  crane::shared_child_slot<Expr> a1) {
    return Expr(EEq{a0.take(), a1.take()});
  }

  static Expr eif(Ty t, crane::shared_child_slot<Expr> a1,
                  crane::shared_child_slot<Expr> a2,
                  crane::shared_child_slot<Expr> a3) {
    return Expr(EIf{t, a1.take(), a2.take(), a3.take()});
  }

  // MANIPULATORS
  ~Expr() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<ENat>(v_mut())) {
      return;
    }
    if (std::holds_alternative<EBool>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<EAdd>(&v_mut())) {
      if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
            (_alt->a1 && _alt->a1.use_count() == 1))) {
        return;
      }
    }
    if (auto *_alt = std::get_if<EEq>(&v_mut())) {
      if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
            (_alt->a1 && _alt->a1.use_count() == 1))) {
        return;
      }
    }
    if (auto *_alt = std::get_if<EIf>(&v_mut())) {
      if (!((_alt->a1 && _alt->a1.use_count() == 1) ||
            (_alt->a2 && _alt->a2.use_count() == 1) ||
            (_alt->a3 && _alt->a3.use_count() == 1))) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Expr>> _stack = {};
    auto _drain = [&](variant_t &_v) {
      if (auto *_alt = std::get_if<EAdd>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          _stack.push_back(std::move(_alt->a0));
        }
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          _stack.push_back(std::move(_alt->a1));
        }
      }
      if (auto *_alt = std::get_if<EEq>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          _stack.push_back(std::move(_alt->a0));
        }
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          _stack.push_back(std::move(_alt->a1));
        }
      }
      if (auto *_alt = std::get_if<EIf>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          _stack.push_back(std::move(_alt->a1));
        }
        if (_alt->a2 && _alt->a2.use_count() == 1) {
          _stack.push_back(std::move(_alt->a2));
        }
        if (_alt->a3 && _alt->a3.use_count() == 1) {
          _stack.push_back(std::move(_alt->a3));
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

  Expr(const Expr &) = default;
  Expr &operator=(const Expr &) = default;
  Expr(Expr &&) = default;
  Expr &operator=(Expr &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  crane::obj eval(Ty _x) const;
};

inline crane::obj Expr::eval(Ty _x) const {
  const Expr *_self = this;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const Expr *_self;
    Ty _x;
  };

  struct _after_first_eval {
    const Expr *b;
  };

  struct _after_second_eval {
    crane::obj eval_result;
  };

  struct _after_first_eval_in_EEq {
    const Expr *b;
  };

  struct _after_second_eval_in_EEq {
    crane::obj eval_result;
  };

  struct _after_first_eval_in_EIf {
    Ty t0;
    const Expr *th;
    const Expr *el;
  };

  using _frame = std::variant<
      _call, _after_first_eval, _after_second_eval, _after_first_eval_in_EEq,
      _after_second_eval_in_EEq, _after_first_eval_in_EIf>;
  crane::obj _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_self, _x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [_self, _x] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<Expr::ENat>(_self->v())) {
        const auto &[n] = std::get<Expr::ENat>(_self->v());
        _result = std::move(n);
      } else if (std::holds_alternative<Expr::EBool>(_self->v())) {
        const auto &[b] = std::get<Expr::EBool>(_self->v());
        _result = std::move(b);
      } else if (std::holds_alternative<Expr::EAdd>(_self->v())) {
        const auto &[a, b] = std::get<Expr::EAdd>(_self->v());
        _stack.emplace_back(_after_first_eval{b.get()});
        _stack.emplace_back(_call{a.get(), Ty::TNAT});
      } else if (std::holds_alternative<Expr::EEq>(_self->v())) {
        const auto &[a, b] = std::get<Expr::EEq>(_self->v());
        _stack.emplace_back(_after_first_eval_in_EEq{b.get()});
        _stack.emplace_back(_call{a.get(), Ty::TNAT});
      } else {
        const auto &[t0, c, th, el] = std::get<Expr::EIf>(_self->v());
        _stack.emplace_back(_after_first_eval_in_EIf{t0, th.get(), el.get()});
        _stack.emplace_back(_call{c.get(), Ty::TBOOL});
      }
    } else if (std::holds_alternative<_after_first_eval>(_popped)) {
      auto [b_ptr] = std::move(std::get<_after_first_eval>(_popped));
      _stack.pop_back();
      const Expr &b = *b_ptr;
      _stack.emplace_back(_after_second_eval{std::move(_result)});
      _stack.emplace_back(_call{b_ptr, Ty::TNAT});
    } else if (std::holds_alternative<_after_second_eval>(_popped)) {
      auto [eval_result] = std::move(std::get<_after_second_eval>(_popped));
      _stack.pop_back();
      _result = crane::any_cast<uint64_t>(std::move(eval_result)) +
                crane::any_cast<uint64_t>(std::move(_result));
    } else if (std::holds_alternative<_after_first_eval_in_EEq>(_popped)) {
      auto [b_ptr] = std::move(std::get<_after_first_eval_in_EEq>(_popped));
      _stack.pop_back();
      const Expr &b = *b_ptr;
      _stack.emplace_back(_after_second_eval_in_EEq{std::move(_result)});
      _stack.emplace_back(_call{b_ptr, Ty::TNAT});
    } else if (std::holds_alternative<_after_second_eval_in_EEq>(_popped)) {
      auto [eval_result] =
          std::move(std::get<_after_second_eval_in_EEq>(_popped));
      _stack.pop_back();
      _result = crane::any_cast<uint64_t>(std::move(eval_result)) ==
                crane::any_cast<uint64_t>(std::move(_result));
    } else {
      auto [t0, th_ptr, el_ptr] =
          std::move(std::get<_after_first_eval_in_EIf>(_popped));
      _stack.pop_back();
      const Expr &th = *th_ptr;
      const Expr &el = *el_ptr;
      if (crane::any_cast<bool>(std::move(_result))) {
        _stack.emplace_back(_call{th_ptr, t0});
      } else {
        _stack.emplace_back(_call{el_ptr, t0});
      }
    }
  }
  return _result;
}
