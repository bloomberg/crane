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

/// A type-indexed family's recursor, made a method, next to an unrelated
/// inductive.
///
/// With `chain` declared beside `expr`, `expr_rect` becomes a method of `expr`
/// (alone, it stays a function), and the method's head drops the index variable
/// `T2`. The check that the body names no variable the head dropped reported
/// that it names `T2`, though the printed C++ names it nowhere: the method's
/// own self-call carries every type argument, and is printed on its receiver
/// without the ones the head dropped. The check now reads a method callee's
/// type arguments as they are printed.
struct RecursorMethodHeadSibling {
  struct expr {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Bl {
      bool a0;
    };

    struct SuccE {
      std::shared_ptr<expr> a0;
    };

    using variant_t = std::variant<Lit, Bl, SuccE>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Bl _v) : v_(std::move(_v)) {}

    explicit expr(SuccE _v) : v_(std::move(_v)) {}

    static expr lit(uint64_t a0) { return expr(Lit{a0}); }

    static expr bl(bool a0) { return expr(Bl{a0}); }

    static expr succe(crane::shared_child_slot<expr> a0) {
      return expr(SuccE{a0.take()});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<expr> {
        if (auto *_alt = std::get_if<SuccE>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<expr> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    expr(const expr &) = default;
    expr &operator=(const expr &) = default;
    expr(expr &&) = default;
    expr &operator=(expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F0, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
               std::is_invocable_r_v<P, F1 &, const bool &>
    P expr_rec(F0 &&f, F1 &&f0, F2 &&f1) const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of expr_rec.
      struct _call {
        const expr *_self;
      };

      struct _after_expr_rec {
        std::shared_ptr<expr> e0;
      };

      using _frame = std::variant<_call, _after_expr_rec>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<expr::Lit>(_sv.v());
            _result = f(n);
          } else if (std::holds_alternative<expr::Bl>(_sv.v())) {
            const auto &[b] = std::get<expr::Bl>(_sv.v());
            _result = f0(b);
          } else {
            const auto &[e0] = std::get<expr::SuccE>(_sv.v());
            _stack.emplace_back(_after_expr_rec{e0});
            _stack.emplace_back(_call{e0.get()});
          }
        } else {
          auto [e0] = std::move(std::get<_after_expr_rec>(_popped));
          _stack.pop_back();
          _result = f1(*e0, std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
               std::is_invocable_r_v<P, F1 &, const bool &>
    P expr_rect(F0 &&f, F1 &&f0, F2 &&f1) const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of expr_rect.
      struct _call {
        const expr *_self;
      };

      struct _after_expr_rect {
        std::shared_ptr<expr> e0;
      };

      using _frame = std::variant<_call, _after_expr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<expr::Lit>(_sv.v());
            _result = f(n);
          } else if (std::holds_alternative<expr::Bl>(_sv.v())) {
            const auto &[b] = std::get<expr::Bl>(_sv.v());
            _result = f0(b);
          } else {
            const auto &[e0] = std::get<expr::SuccE>(_sv.v());
            _stack.emplace_back(_after_expr_rect{e0});
            _stack.emplace_back(_call{e0.get()});
          }
        } else {
          auto [e0] = std::move(std::get<_after_expr_rect>(_popped));
          _stack.pop_back();
          _result = f1(*e0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct chain {
    // TYPES
    struct Base {
      uint64_t a0;
    };

    struct Next {
      std::shared_ptr<chain> a0;
    };

    using variant_t = std::variant<Base, Next>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    chain() {}

    explicit chain(Base _v) : v_(std::move(_v)) {}

    explicit chain(Next _v) : v_(std::move(_v)) {}

    static chain base(uint64_t a0) { return chain(Base{a0}); }

    static chain next(crane::shared_child_slot<chain> a0) {
      return chain(Next{a0.take()});
    }

    // MANIPULATORS
    ~chain() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<chain> {
        if (auto *_alt = std::get_if<Next>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<chain> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    chain(const chain &) = default;
    chain &operator=(const chain &) = default;
    chain(chain &&) = default;
    chain &operator=(chain &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F0, typename F1>
    P chain_rec(F0 &&f, F1 &&f0) const {
      return this->template chain_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P chain_rect(F0 &&f, F1 &&f0) const {
      const chain *_self = this;

      // Explicit stack for the non-tail recursion of chain_rect.
      struct _call {
        const chain *_self;
      };

      struct _after_chain_rect {
        std::shared_ptr<chain> c0;
      };

      using _frame = std::variant<_call, _after_chain_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<chain::Base>(_sv.v())) {
            const auto &[n] = std::get<chain::Base>(_sv.v());
            _result = f(n);
          } else {
            const auto &[c0] = std::get<chain::Next>(_sv.v());
            _stack.emplace_back(_after_chain_rect{c0});
            _stack.emplace_back(_call{c0.get()});
          }
        } else {
          auto [c0] = std::move(std::get<_after_chain_rect>(_popped));
          _stack.pop_back();
          _result = f0(*c0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const expr sample = expr::succe(expr::lit(UINT64_C(1)));
  static inline const chain sample_chain =
      chain::next(chain::base(UINT64_C(1)));
};
