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

struct WhereClause {
  struct Expr {
    // TYPES
    struct Num {
      uint64_t a0;
    };

    struct Plus {
      std::shared_ptr<Expr> a0;
      std::shared_ptr<Expr> a1;
    };

    struct Times {
      std::shared_ptr<Expr> a0;
      std::shared_ptr<Expr> a1;
    };

    using variant_t = std::variant<Num, Plus, Times>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Expr() {}

    explicit Expr(Num _v) : v_(std::move(_v)) {}

    explicit Expr(Plus _v) : v_(std::move(_v)) {}

    explicit Expr(Times _v) : v_(std::move(_v)) {}

    static Expr num(uint64_t a0) { return Expr(Num{a0}); }

    static Expr plus(crane::shared_child_slot<Expr> a0,
                     crane::shared_child_slot<Expr> a1) {
      return Expr(Plus{a0.take(), a1.take()});
    }

    static Expr times(crane::shared_child_slot<Expr> a0,
                      crane::shared_child_slot<Expr> a1) {
      return Expr(Times{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~Expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Num>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Plus>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Times>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<Expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Plus>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<Times>(&_v)) {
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

    Expr(const Expr &) = default;
    Expr &operator=(const Expr &) = default;
    Expr(Expr &&) = default;
    Expr &operator=(Expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t expr_size() const {
      const Expr *_self = this;

      // Explicit stack for the non-tail recursion of expr_size.
      struct _call {
        const Expr *_self;
      };

      struct _after_first_expr_size {
        const Expr *b;
      };

      struct _after_second_expr_size {
        uint64_t expr_size_result;
      };

      struct _after_first_expr_size_in_Times {
        const Expr *b;
      };

      struct _after_second_expr_size_in_Times {
        uint64_t expr_size_result;
      };

      using _frame = std::variant<
          _call, _after_first_expr_size, _after_second_expr_size,
          _after_first_expr_size_in_Times, _after_second_expr_size_in_Times>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<Expr::Num>(_sv.v())) {
            _result = 1;
          } else if (std::holds_alternative<Expr::Plus>(_sv.v())) {
            const auto &[a, b] = std::get<Expr::Plus>(_sv.v());
            _stack.emplace_back(_after_first_expr_size{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a, b] = std::get<Expr::Times>(_sv.v());
            _stack.emplace_back(_after_first_expr_size_in_Times{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_expr_size>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_expr_size>(_popped));
          _stack.pop_back();
          const Expr &b = *b_ptr;
          _stack.emplace_back(_after_second_expr_size{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_expr_size>(_popped)) {
          auto [expr_size_result] =
              std::move(std::get<_after_second_expr_size>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + expr_size_result + _result;
        } else if (std::holds_alternative<_after_first_expr_size_in_Times>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_expr_size_in_Times>(_popped));
          _stack.pop_back();
          const Expr &b = *b_ptr;
          _stack.emplace_back(_after_second_expr_size_in_Times{_result});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [expr_size_result] =
              std::move(std::get<_after_second_expr_size_in_Times>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + expr_size_result + _result;
        }
      }
      return _result;
    }

    uint64_t eval() const {
      const Expr *_self = this;

      // Explicit stack for the non-tail recursion of eval.
      struct _call {
        const Expr *_self;
      };

      struct _after_first_eval {
        const Expr *b;
      };

      struct _after_second_eval {
        uint64_t eval_result;
      };

      struct _after_first_eval_in_Times {
        const Expr *b;
      };

      struct _after_second_eval_in_Times {
        uint64_t eval_result;
      };

      using _frame =
          std::variant<_call, _after_first_eval, _after_second_eval,
                       _after_first_eval_in_Times, _after_second_eval_in_Times>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<Expr::Num>(_sv.v())) {
            const auto &[n] = std::get<Expr::Num>(_sv.v());
            _result = std::move(n);
          } else if (std::holds_alternative<Expr::Plus>(_sv.v())) {
            const auto &[a, b] = std::get<Expr::Plus>(_sv.v());
            _stack.emplace_back(_after_first_eval{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a, b] = std::get<Expr::Times>(_sv.v());
            _stack.emplace_back(_after_first_eval_in_Times{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_eval>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval>(_popped));
          _stack.pop_back();
          const Expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval>(_popped)) {
          auto [eval_result] = std::move(std::get<_after_second_eval>(_popped));
          _stack.pop_back();
          _result = eval_result + _result;
        } else if (std::holds_alternative<_after_first_eval_in_Times>(_popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_eval_in_Times>(_popped));
          _stack.pop_back();
          const Expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_in_Times{_result});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [eval_result] =
              std::move(std::get<_after_second_eval_in_Times>(_popped));
          _stack.pop_back();
          _result = eval_result * _result;
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1, typename F2>
    P Expr_rec(F0 &&f, F1 &&f0, F2 &&f1) const {
      return this->template Expr_rect<P>(f, f0, f1);
    }

    template <typename P, typename F0, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P Expr_rect(F0 &&f, F1 &&f0, F2 &&f1) const {
      const Expr *_self = this;

      // Explicit stack for the non-tail recursion of Expr_rect.
      struct _call {
        const Expr *_self;
      };

      struct _after_first_Expr_rect {
        std::shared_ptr<Expr> e0;
        const Expr *e1;
      };

      struct _after_second_Expr_rect {
        std::shared_ptr<Expr> e0;
        const Expr *e1;
        P Expr_rect_result;
      };

      struct _after_first_Expr_rect_in_Times {
        std::shared_ptr<Expr> e0;
        const Expr *e1;
      };

      struct _after_second_Expr_rect_in_Times {
        std::shared_ptr<Expr> e0;
        const Expr *e1;
        P Expr_rect_result;
      };

      using _frame = std::variant<
          _call, _after_first_Expr_rect, _after_second_Expr_rect,
          _after_first_Expr_rect_in_Times, _after_second_Expr_rect_in_Times>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<Expr::Num>(_sv.v())) {
            const auto &[n] = std::get<Expr::Num>(_sv.v());
            _result = f(n);
          } else if (std::holds_alternative<Expr::Plus>(_sv.v())) {
            const auto &[e0, e1] = std::get<Expr::Plus>(_sv.v());
            _stack.emplace_back(_after_first_Expr_rect{e0, e1.get()});
            _stack.emplace_back(_call{e0.get()});
          } else {
            const auto &[e0, e1] = std::get<Expr::Times>(_sv.v());
            _stack.emplace_back(_after_first_Expr_rect_in_Times{e0, e1.get()});
            _stack.emplace_back(_call{e0.get()});
          }
        } else if (std::holds_alternative<_after_first_Expr_rect>(_popped)) {
          auto [e0, e1_ptr] =
              std::move(std::get<_after_first_Expr_rect>(_popped));
          _stack.pop_back();
          const Expr &e1 = *e1_ptr;
          _stack.emplace_back(
              _after_second_Expr_rect{std::move(e0), &e1, std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else if (std::holds_alternative<_after_second_Expr_rect>(_popped)) {
          auto [e0, e1_ptr, Expr_rect_result] =
              std::move(std::get<_after_second_Expr_rect>(_popped));
          _stack.pop_back();
          const Expr &e1 = *e1_ptr;
          _result =
              f0(*e0, std::move(Expr_rect_result), e1, std::move(_result));
        } else if (std::holds_alternative<_after_first_Expr_rect_in_Times>(
                       _popped)) {
          auto [e0, e1_ptr] =
              std::move(std::get<_after_first_Expr_rect_in_Times>(_popped));
          _stack.pop_back();
          const Expr &e1 = *e1_ptr;
          _stack.emplace_back(_after_second_Expr_rect_in_Times{
              std::move(e0), &e1, std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else {
          auto [e0, e1_ptr, Expr_rect_result] =
              std::move(std::get<_after_second_Expr_rect_in_Times>(_popped));
          _stack.pop_back();
          const Expr &e1 = *e1_ptr;
          _result =
              f1(*e0, std::move(Expr_rect_result), e1, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct BExpr {
    // TYPES
    struct BTrue {};

    struct BFalse {};

    struct BAnd {
      std::shared_ptr<BExpr> a0;
      std::shared_ptr<BExpr> a1;
    };

    struct BOr {
      std::shared_ptr<BExpr> a0;
      std::shared_ptr<BExpr> a1;
    };

    struct BNot {
      std::shared_ptr<BExpr> a0;
    };

    using variant_t = std::variant<BTrue, BFalse, BAnd, BOr, BNot>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    BExpr() {}

    explicit BExpr(BTrue _v) : v_(_v) {}

    explicit BExpr(BFalse _v) : v_(_v) {}

    explicit BExpr(BAnd _v) : v_(std::move(_v)) {}

    explicit BExpr(BOr _v) : v_(std::move(_v)) {}

    explicit BExpr(BNot _v) : v_(std::move(_v)) {}

    static BExpr btrue() { return BExpr(BTrue{}); }

    static BExpr bfalse() { return BExpr(BFalse{}); }

    static BExpr band(crane::shared_child_slot<BExpr> a0,
                      crane::shared_child_slot<BExpr> a1) {
      return BExpr(BAnd{a0.take(), a1.take()});
    }

    static BExpr bor(crane::shared_child_slot<BExpr> a0,
                     crane::shared_child_slot<BExpr> a1) {
      return BExpr(BOr{a0.take(), a1.take()});
    }

    static BExpr bnot(crane::shared_child_slot<BExpr> a0) {
      return BExpr(BNot{a0.take()});
    }

    // MANIPULATORS
    ~BExpr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<BTrue>(v_mut())) {
        return;
      }
      if (std::holds_alternative<BFalse>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<BAnd>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<BOr>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<BNot>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<BExpr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<BAnd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BOr>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BNot>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    BExpr(const BExpr &) = default;
    BExpr &operator=(const BExpr &) = default;
    BExpr(BExpr &&) = default;
    BExpr &operator=(BExpr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool beval() const {
      const BExpr *_self = this;

      // Explicit stack for the non-tail recursion of beval.
      struct _call {
        const BExpr *_self;
      };

      struct _after_first_beval {
        const BExpr *b;
      };

      struct _after_second_beval {
        bool beval_result;
      };

      struct _after_first_beval_in_BOr {
        const BExpr *b;
      };

      struct _after_second_beval_in_BOr {
        bool beval_result;
      };

      struct _after_beval {};

      using _frame = std::variant<
          _call, _after_first_beval, _after_second_beval,
          _after_first_beval_in_BOr, _after_second_beval_in_BOr, _after_beval>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<BExpr::BTrue>(_sv.v())) {
            _result = true;
          } else if (std::holds_alternative<BExpr::BFalse>(_sv.v())) {
            _result = false;
          } else if (std::holds_alternative<BExpr::BAnd>(_sv.v())) {
            const auto &[a, b] = std::get<BExpr::BAnd>(_sv.v());
            _stack.emplace_back(_after_first_beval{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<BExpr::BOr>(_sv.v())) {
            const auto &[a, b] = std::get<BExpr::BOr>(_sv.v());
            _stack.emplace_back(_after_first_beval_in_BOr{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a] = std::get<BExpr::BNot>(_sv.v());
            _stack.emplace_back(_after_beval{});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_beval>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_beval>(_popped));
          _stack.pop_back();
          const BExpr &b = *b_ptr;
          _stack.emplace_back(_after_second_beval{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_beval>(_popped)) {
          auto [beval_result] =
              std::move(std::get<_after_second_beval>(_popped));
          _stack.pop_back();
          _result = beval_result && _result;
        } else if (std::holds_alternative<_after_first_beval_in_BOr>(_popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_beval_in_BOr>(_popped));
          _stack.pop_back();
          const BExpr &b = *b_ptr;
          _stack.emplace_back(_after_second_beval_in_BOr{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_beval_in_BOr>(_popped)) {
          auto [beval_result] =
              std::move(std::get<_after_second_beval_in_BOr>(_popped));
          _stack.pop_back();
          _result = beval_result || _result;
        } else {
          _stack.pop_back();
          _result = !_result;
        }
      }
      return _result;
    }

    template <typename P, typename F2, typename F3, typename F4>
    P BExpr_rec(P f, P f0, F2 &&f1, F3 &&f2, F4 &&f3) const {
      return this->template BExpr_rect<P>(std::move(f), std::move(f0), f1, f2,
                                          f3);
    }

    template <typename P, typename F2, typename F3, typename F4>
    P BExpr_rect(P f, P f0, F2 &&f1, F3 &&f2, F4 &&f3) const {
      const BExpr *_self = this;

      // Explicit stack for the non-tail recursion of BExpr_rect.
      struct _call {
        const BExpr *_self;
      };

      struct _after_first_BExpr_rect {
        std::shared_ptr<BExpr> b0;
        const BExpr *b1;
      };

      struct _after_second_BExpr_rect {
        std::shared_ptr<BExpr> b0;
        const BExpr *b1;
        P BExpr_rect_result;
      };

      struct _after_first_BExpr_rect_in_BOr {
        std::shared_ptr<BExpr> b0;
        const BExpr *b1;
      };

      struct _after_second_BExpr_rect_in_BOr {
        std::shared_ptr<BExpr> b0;
        const BExpr *b1;
        P BExpr_rect_result;
      };

      struct _after_BExpr_rect {
        std::shared_ptr<BExpr> b0;
      };

      using _frame =
          std::variant<_call, _after_first_BExpr_rect, _after_second_BExpr_rect,
                       _after_first_BExpr_rect_in_BOr,
                       _after_second_BExpr_rect_in_BOr, _after_BExpr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<BExpr::BTrue>(_sv.v())) {
            _result = f;
          } else if (std::holds_alternative<BExpr::BFalse>(_sv.v())) {
            _result = f0;
          } else if (std::holds_alternative<BExpr::BAnd>(_sv.v())) {
            const auto &[b0, b1] = std::get<BExpr::BAnd>(_sv.v());
            _stack.emplace_back(_after_first_BExpr_rect{b0, b1.get()});
            _stack.emplace_back(_call{b0.get()});
          } else if (std::holds_alternative<BExpr::BOr>(_sv.v())) {
            const auto &[b0, b1] = std::get<BExpr::BOr>(_sv.v());
            _stack.emplace_back(_after_first_BExpr_rect_in_BOr{b0, b1.get()});
            _stack.emplace_back(_call{b0.get()});
          } else {
            const auto &[b0] = std::get<BExpr::BNot>(_sv.v());
            _stack.emplace_back(_after_BExpr_rect{b0});
            _stack.emplace_back(_call{b0.get()});
          }
        } else if (std::holds_alternative<_after_first_BExpr_rect>(_popped)) {
          auto [b0, b1_ptr] =
              std::move(std::get<_after_first_BExpr_rect>(_popped));
          _stack.pop_back();
          const BExpr &b1 = *b1_ptr;
          _stack.emplace_back(
              _after_second_BExpr_rect{std::move(b0), &b1, std::move(_result)});
          _stack.emplace_back(_call{b1_ptr});
        } else if (std::holds_alternative<_after_second_BExpr_rect>(_popped)) {
          auto [b0, b1_ptr, BExpr_rect_result] =
              std::move(std::get<_after_second_BExpr_rect>(_popped));
          _stack.pop_back();
          const BExpr &b1 = *b1_ptr;
          _result =
              f1(*b0, std::move(BExpr_rect_result), b1, std::move(_result));
        } else if (std::holds_alternative<_after_first_BExpr_rect_in_BOr>(
                       _popped)) {
          auto [b0, b1_ptr] =
              std::move(std::get<_after_first_BExpr_rect_in_BOr>(_popped));
          _stack.pop_back();
          const BExpr &b1 = *b1_ptr;
          _stack.emplace_back(_after_second_BExpr_rect_in_BOr{
              std::move(b0), &b1, std::move(_result)});
          _stack.emplace_back(_call{b1_ptr});
        } else if (std::holds_alternative<_after_second_BExpr_rect_in_BOr>(
                       _popped)) {
          auto [b0, b1_ptr, BExpr_rect_result] =
              std::move(std::get<_after_second_BExpr_rect_in_BOr>(_popped));
          _stack.pop_back();
          const BExpr &b1 = *b1_ptr;
          _result =
              f2(*b0, std::move(BExpr_rect_result), b1, std::move(_result));
        } else {
          auto [b0] = std::move(std::get<_after_BExpr_rect>(_popped));
          _stack.pop_back();
          _result = f3(*b0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct AExpr {
    // TYPES
    struct ANum {
      uint64_t a0;
    };

    struct APlus {
      std::shared_ptr<AExpr> a0;
      std::shared_ptr<AExpr> a1;
    };

    struct AIf {
      BExpr a0;
      std::shared_ptr<AExpr> a1;
      std::shared_ptr<AExpr> a2;
    };

    using variant_t = std::variant<ANum, APlus, AIf>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    AExpr() {}

    explicit AExpr(ANum _v) : v_(std::move(_v)) {}

    explicit AExpr(APlus _v) : v_(std::move(_v)) {}

    explicit AExpr(AIf _v) : v_(std::move(_v)) {}

    static AExpr anum(uint64_t a0) { return AExpr(ANum{a0}); }

    static AExpr aplus(crane::shared_child_slot<AExpr> a0,
                       crane::shared_child_slot<AExpr> a1) {
      return AExpr(APlus{a0.take(), a1.take()});
    }

    static AExpr aif(BExpr a0, crane::shared_child_slot<AExpr> a1,
                     crane::shared_child_slot<AExpr> a2) {
      return AExpr(AIf{std::move(a0), a1.take(), a2.take()});
    }

    // MANIPULATORS
    ~AExpr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<ANum>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<APlus>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<AIf>(&v_mut())) {
        if (!((_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<AExpr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<APlus>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<AIf>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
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

    AExpr(const AExpr &) = default;
    AExpr &operator=(const AExpr &) = default;
    AExpr(AExpr &&) = default;
    AExpr &operator=(AExpr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t aeval() const {
      const AExpr *_self = this;

      // Explicit stack for the non-tail recursion of aeval.
      struct _call {
        const AExpr *_self;
      };

      struct _after_first_aeval {
        const AExpr *b;
      };

      struct _after_second_aeval {
        uint64_t aeval_result;
      };

      using _frame =
          std::variant<_call, _after_first_aeval, _after_second_aeval>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<AExpr::ANum>(_sv.v())) {
            const auto &[n] = std::get<AExpr::ANum>(_sv.v());
            _result = std::move(n);
          } else if (std::holds_alternative<AExpr::APlus>(_sv.v())) {
            const auto &[a, b] = std::get<AExpr::APlus>(_sv.v());
            _stack.emplace_back(_after_first_aeval{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[c, t, f] = std::get<AExpr::AIf>(_sv.v());
            if (c.beval()) {
              _stack.emplace_back(_call{t.get()});
            } else {
              _stack.emplace_back(_call{f.get()});
            }
          }
        } else if (std::holds_alternative<_after_first_aeval>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_aeval>(_popped));
          _stack.pop_back();
          const AExpr &b = *b_ptr;
          _stack.emplace_back(_after_second_aeval{_result});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [aeval_result] =
              std::move(std::get<_after_second_aeval>(_popped));
          _stack.pop_back();
          _result = aeval_result + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1, typename F2>
    P AExpr_rec(F0 &&f, F1 &&f0, F2 &&f1) const {
      return this->template AExpr_rect<P>(f, f0, f1);
    }

    template <typename P, typename F0, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P AExpr_rect(F0 &&f, F1 &&f0, F2 &&f1) const {
      const AExpr *_self = this;

      // Explicit stack for the non-tail recursion of AExpr_rect.
      struct _call {
        const AExpr *_self;
      };

      struct _after_first_AExpr_rect {
        std::shared_ptr<AExpr> a0;
        const AExpr *a1;
      };

      struct _after_second_AExpr_rect {
        std::shared_ptr<AExpr> a0;
        const AExpr *a1;
        P AExpr_rect_result;
      };

      struct _after_first_AExpr_rect_in_AIf {
        BExpr b;
        std::shared_ptr<AExpr> a0;
        const AExpr *a1;
      };

      struct _after_second_AExpr_rect_in_AIf {
        BExpr b;
        std::shared_ptr<AExpr> a0;
        const AExpr *a1;
        P AExpr_rect_result;
      };

      using _frame = std::variant<
          _call, _after_first_AExpr_rect, _after_second_AExpr_rect,
          _after_first_AExpr_rect_in_AIf, _after_second_AExpr_rect_in_AIf>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<AExpr::ANum>(_sv.v())) {
            const auto &[n] = std::get<AExpr::ANum>(_sv.v());
            _result = f(n);
          } else if (std::holds_alternative<AExpr::APlus>(_sv.v())) {
            const auto &[a0, a1] = std::get<AExpr::APlus>(_sv.v());
            _stack.emplace_back(_after_first_AExpr_rect{a0, a1.get()});
            _stack.emplace_back(_call{a0.get()});
          } else {
            const auto &[b, a0, a1] = std::get<AExpr::AIf>(_sv.v());
            _stack.emplace_back(_after_first_AExpr_rect_in_AIf{b, a0,
                                                               a1.get()});
            _stack.emplace_back(_call{a0.get()});
          }
        } else if (std::holds_alternative<_after_first_AExpr_rect>(_popped)) {
          auto [a0, a1_ptr] =
              std::move(std::get<_after_first_AExpr_rect>(_popped));
          _stack.pop_back();
          const AExpr &a1 = *a1_ptr;
          _stack.emplace_back(
              _after_second_AExpr_rect{std::move(a0), &a1, std::move(_result)});
          _stack.emplace_back(_call{a1_ptr});
        } else if (std::holds_alternative<_after_second_AExpr_rect>(_popped)) {
          auto [a0, a1_ptr, AExpr_rect_result] =
              std::move(std::get<_after_second_AExpr_rect>(_popped));
          _stack.pop_back();
          const AExpr &a1 = *a1_ptr;
          _result =
              f0(*a0, std::move(AExpr_rect_result), a1, std::move(_result));
        } else if (std::holds_alternative<_after_first_AExpr_rect_in_AIf>(
                       _popped)) {
          auto [b, a0, a1_ptr] =
              std::move(std::get<_after_first_AExpr_rect_in_AIf>(_popped));
          _stack.pop_back();
          const AExpr &a1 = *a1_ptr;
          _stack.emplace_back(_after_second_AExpr_rect_in_AIf{
              std::move(b), std::move(a0), &a1, std::move(_result)});
          _stack.emplace_back(_call{a1_ptr});
        } else {
          auto [b, a0, a1_ptr, AExpr_rect_result] =
              std::move(std::get<_after_second_AExpr_rect_in_AIf>(_popped));
          _stack.pop_back();
          const AExpr &a1 = *a1_ptr;
          _result =
              f1(b, *a0, std::move(AExpr_rect_result), a1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const uint64_t test_eval_plus =
      Expr::plus(Expr::num(UINT64_C(3)), Expr::num(UINT64_C(4))).eval();
  static inline const uint64_t test_eval_times =
      Expr::times(Expr::num(UINT64_C(5)), Expr::num(UINT64_C(6))).eval();
  static inline const uint64_t test_eval_nested =
      Expr::plus(Expr::times(Expr::num(UINT64_C(2)), Expr::num(UINT64_C(3))),
                 Expr::num(UINT64_C(1)))
          .eval();
  static inline const uint64_t test_size =
      Expr::plus(Expr::times(Expr::num(UINT64_C(2)), Expr::num(UINT64_C(3))),
                 Expr::num(UINT64_C(1)))
          .expr_size();
  static inline const bool test_beval =
      BExpr::band(BExpr::btrue(), BExpr::bnot(BExpr::bfalse())).beval();
  static inline const uint64_t test_aeval =
      AExpr::aif(BExpr::band(BExpr::btrue(), BExpr::btrue()),
                 AExpr::anum(UINT64_C(10)), AExpr::anum(UINT64_C(20)))
          .aeval();
};
