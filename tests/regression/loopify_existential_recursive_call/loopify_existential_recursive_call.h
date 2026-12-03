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

/// Recursive calls at a constructor's existential types, read at the function's
/// own result type, in a function Loopify lowers to a machine with a stack of
/// frames.
///
/// In `(eval x, eval y)` each call is at a type `pairE` hides, which no C++
/// type spells, so only the box `eval` returns can hold its value. The pair
/// reads it at `eval`'s own result type `A`, and translation read a boxed
/// temporary at `A` by casting it to `eval`'s template parameter, which in a
/// machine is the outermost call's: a `bool` component would have been cast to
/// the `nat` of the whole. So Normalize left these calls in place, ordinary C++
/// calls inside `eval`'s machine, and a `fstE`/`pairE` nest a hundred thousand
/// deep exhausted the stack. Such a temporary now stays the box, and the calls
/// are bound and resumed like any other. (`fst (eval p)` reads its call through
/// a coercion into a pair: see `regression/loopify_coerced_recursive_call`.).
struct LoopifyExistentialRecursiveCall {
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

    struct Ite {
      std::shared_ptr<expr> a;
      std::shared_ptr<expr> a1;
      std::shared_ptr<expr> a2;
    };

    struct PairE {
      std::shared_ptr<expr> a;
      std::shared_ptr<expr> b;
    };

    struct FstE {
      std::shared_ptr<expr> a;
    };

    using variant_t = std::variant<Lit, Bl, SuccE, Ite, PairE, FstE>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Bl _v) : v_(std::move(_v)) {}

    explicit expr(SuccE _v) : v_(std::move(_v)) {}

    explicit expr(Ite _v) : v_(std::move(_v)) {}

    explicit expr(PairE _v) : v_(std::move(_v)) {}

    explicit expr(FstE _v) : v_(std::move(_v)) {}

    static expr lit(uint64_t a0) { return expr(Lit{a0}); }

    static expr bl(bool a0) { return expr(Bl{a0}); }

    static expr succe(crane::shared_child_slot<expr> a0) {
      return expr(SuccE{a0.take()});
    }

    static expr ite(crane::shared_child_slot<expr> a,
                    crane::shared_child_slot<expr> a1,
                    crane::shared_child_slot<expr> a2) {
      return expr(Ite{a.take(), a1.take(), a2.take()});
    }

    static expr paire(crane::shared_child_slot<expr> a,
                      crane::shared_child_slot<expr> b) {
      return expr(PairE{a.take(), b.take()});
    }

    static expr fste(crane::shared_child_slot<expr> a) {
      return expr(FstE{a.take()});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (std::holds_alternative<Bl>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<SuccE>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Ite>(&v_mut())) {
        if (!((_alt->a && _alt->a.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<PairE>(&v_mut())) {
        if (!((_alt->a && _alt->a.use_count() == 1) ||
              (_alt->b && _alt->b.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<FstE>(&v_mut())) {
        if (!(_alt->a && _alt->a.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<SuccE>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
        if (auto *_alt = std::get_if<Ite>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
        }
        if (auto *_alt = std::get_if<PairE>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
          }
          if (_alt->b && _alt->b.use_count() == 1) {
            _stack.push_back(std::move(_alt->b));
          }
        }
        if (auto *_alt = std::get_if<FstE>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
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

    expr(const expr &) = default;
    expr &operator=(const expr &) = default;
    expr(expr &&) = default;
    expr &operator=(expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const bool &>
  static P expr_rect(F &&f, G &&f0, H &&f1, I &&f2, J &&f3, K &&f4,
                     const expr &e) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const expr *e;
    };

    struct _after_expr_rect {
      std::shared_ptr<expr> e0;
    };

    struct _after_first_expr_rect {
      std::shared_ptr<expr> e0;
      const expr *e1;
      const expr *e2;
    };

    struct _after_second_expr_rect {
      std::shared_ptr<expr> e0;
      const expr *e1;
      const expr *e2;
      P expr_rect_result;
    };

    struct _after_third_expr_rect {
      std::shared_ptr<expr> e0;
      const expr *e1;
      const expr *e2;
      P expr_rect_result_0;
      P expr_rect_result_1;
    };

    struct _after_first_expr_rect_in_PairE {
      std::shared_ptr<expr> e0;
      const expr *e1;
    };

    struct _after_second_expr_rect_in_PairE {
      std::shared_ptr<expr> e0;
      const expr *e1;
      P expr_rect_result;
    };

    struct _after_expr_rect_in_FstE {
      std::shared_ptr<expr> e0;
    };

    using _frame = std::variant<_call, _after_expr_rect, _after_first_expr_rect,
                                _after_second_expr_rect, _after_third_expr_rect,
                                _after_first_expr_rect_in_PairE,
                                _after_second_expr_rect_in_PairE,
                                _after_expr_rect_in_FstE>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const expr &e = *std::get<_call>(_popped).e;
        _stack.pop_back();
        if (std::holds_alternative<expr::Lit>(e.v())) {
          const auto &[n] = std::get<expr::Lit>(e.v());
          _result = f(n);
        } else if (std::holds_alternative<expr::Bl>(e.v())) {
          const auto &[b] = std::get<expr::Bl>(e.v());
          _result = f0(b);
        } else if (std::holds_alternative<expr::SuccE>(e.v())) {
          const auto &[e0] = std::get<expr::SuccE>(e.v());
          _stack.emplace_back(_after_expr_rect{e0});
          _stack.emplace_back(_call{e0.get()});
        } else if (std::holds_alternative<expr::Ite>(e.v())) {
          const auto &[e0, e1, e2] = std::get<expr::Ite>(e.v());
          _stack.emplace_back(_after_first_expr_rect{e0, e1.get(), e2.get()});
          _stack.emplace_back(_call{e0.get()});
        } else if (std::holds_alternative<expr::PairE>(e.v())) {
          const auto &[e0, e1] = std::get<expr::PairE>(e.v());
          _stack.emplace_back(_after_first_expr_rect_in_PairE{e0, e1.get()});
          _stack.emplace_back(_call{e0.get()});
        } else {
          const auto &[e0] = std::get<expr::FstE>(e.v());
          _stack.emplace_back(_after_expr_rect_in_FstE{e0});
          _stack.emplace_back(_call{e0.get()});
        }
      } else if (std::holds_alternative<_after_expr_rect>(_popped)) {
        auto [e0] = std::move(std::get<_after_expr_rect>(_popped));
        _stack.pop_back();
        _result = f1(*e0, std::move(_result));
      } else if (std::holds_alternative<_after_first_expr_rect>(_popped)) {
        const expr &e1 = *std::get<_after_first_expr_rect>(_popped).e1;
        const expr &e2 = *std::get<_after_first_expr_rect>(_popped).e2;
        auto [e0, _, _] = std::move(std::get<_after_first_expr_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_expr_rect{std::move(e0), &e1, &e2,
                                                    std::move(_result)});
        _stack.emplace_back(_call{&e1});
      } else if (std::holds_alternative<_after_second_expr_rect>(_popped)) {
        const expr &e1 = *std::get<_after_second_expr_rect>(_popped).e1;
        const expr &e2 = *std::get<_after_second_expr_rect>(_popped).e2;
        auto [e0, _, _, expr_rect_result] =
            std::move(std::get<_after_second_expr_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_third_expr_rect{std::move(e0), &e1, &e2,
                                                   std::move(expr_rect_result),
                                                   std::move(_result)});
        _stack.emplace_back(_call{&e2});
      } else if (std::holds_alternative<_after_third_expr_rect>(_popped)) {
        const expr &e1 = *std::get<_after_third_expr_rect>(_popped).e1;
        const expr &e2 = *std::get<_after_third_expr_rect>(_popped).e2;
        auto [e0, _, _, expr_rect_result_0, expr_rect_result_1] =
            std::move(std::get<_after_third_expr_rect>(_popped));
        _stack.pop_back();
        _result = crane_any_cast<P>(
            f2(*e0, std::move(expr_rect_result_0), e1,
               std::move(expr_rect_result_1), e2, std::move(_result)));
      } else if (std::holds_alternative<_after_first_expr_rect_in_PairE>(
                     _popped)) {
        const expr &e1 = *std::get<_after_first_expr_rect_in_PairE>(_popped).e1;
        auto [e0, _] =
            std::move(std::get<_after_first_expr_rect_in_PairE>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_expr_rect_in_PairE{std::move(e0), &e1,
                                             std::move(_result)});
        _stack.emplace_back(_call{&e1});
      } else if (std::holds_alternative<_after_second_expr_rect_in_PairE>(
                     _popped)) {
        const expr &e1 =
            *std::get<_after_second_expr_rect_in_PairE>(_popped).e1;
        auto [e0, _, expr_rect_result] =
            std::move(std::get<_after_second_expr_rect_in_PairE>(_popped));
        _stack.pop_back();
        _result = crane_any_cast<P>(
            f3(*e0, std::move(expr_rect_result), e1, std::move(_result)));
      } else {
        auto [e0] = std::move(std::get<_after_expr_rect_in_FstE>(_popped));
        _stack.pop_back();
        _result = crane_any_cast<P>(f4(*e0, std::move(_result)));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const bool &>
  static P expr_rec(F &&f, G &&f0, H &&f1, I &&f2, J &&f3, K &&f4,
                    const expr &e) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const expr *e;
    };

    struct _after_expr_rec {
      std::shared_ptr<expr> e0;
    };

    struct _after_first_expr_rec {
      std::shared_ptr<expr> e0;
      const expr *e1;
      const expr *e2;
    };

    struct _after_second_expr_rec {
      std::shared_ptr<expr> e0;
      const expr *e1;
      const expr *e2;
      P expr_rec_result;
    };

    struct _after_third_expr_rec {
      std::shared_ptr<expr> e0;
      const expr *e1;
      const expr *e2;
      P expr_rec_result_0;
      P expr_rec_result_1;
    };

    struct _after_first_expr_rec_in_PairE {
      std::shared_ptr<expr> e0;
      const expr *e1;
    };

    struct _after_second_expr_rec_in_PairE {
      std::shared_ptr<expr> e0;
      const expr *e1;
      P expr_rec_result;
    };

    struct _after_expr_rec_in_FstE {
      std::shared_ptr<expr> e0;
    };

    using _frame = std::variant<
        _call, _after_expr_rec, _after_first_expr_rec, _after_second_expr_rec,
        _after_third_expr_rec, _after_first_expr_rec_in_PairE,
        _after_second_expr_rec_in_PairE, _after_expr_rec_in_FstE>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const expr &e = *std::get<_call>(_popped).e;
        _stack.pop_back();
        if (std::holds_alternative<expr::Lit>(e.v())) {
          const auto &[n] = std::get<expr::Lit>(e.v());
          _result = f(n);
        } else if (std::holds_alternative<expr::Bl>(e.v())) {
          const auto &[b] = std::get<expr::Bl>(e.v());
          _result = f0(b);
        } else if (std::holds_alternative<expr::SuccE>(e.v())) {
          const auto &[e0] = std::get<expr::SuccE>(e.v());
          _stack.emplace_back(_after_expr_rec{e0});
          _stack.emplace_back(_call{e0.get()});
        } else if (std::holds_alternative<expr::Ite>(e.v())) {
          const auto &[e0, e1, e2] = std::get<expr::Ite>(e.v());
          _stack.emplace_back(_after_first_expr_rec{e0, e1.get(), e2.get()});
          _stack.emplace_back(_call{e0.get()});
        } else if (std::holds_alternative<expr::PairE>(e.v())) {
          const auto &[e0, e1] = std::get<expr::PairE>(e.v());
          _stack.emplace_back(_after_first_expr_rec_in_PairE{e0, e1.get()});
          _stack.emplace_back(_call{e0.get()});
        } else {
          const auto &[e0] = std::get<expr::FstE>(e.v());
          _stack.emplace_back(_after_expr_rec_in_FstE{e0});
          _stack.emplace_back(_call{e0.get()});
        }
      } else if (std::holds_alternative<_after_expr_rec>(_popped)) {
        auto [e0] = std::move(std::get<_after_expr_rec>(_popped));
        _stack.pop_back();
        _result = f1(*e0, std::move(_result));
      } else if (std::holds_alternative<_after_first_expr_rec>(_popped)) {
        const expr &e1 = *std::get<_after_first_expr_rec>(_popped).e1;
        const expr &e2 = *std::get<_after_first_expr_rec>(_popped).e2;
        auto [e0, _, _] = std::move(std::get<_after_first_expr_rec>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_expr_rec{std::move(e0), &e1, &e2,
                                   std::move(_result)});
        _stack.emplace_back(_call{&e1});
      } else if (std::holds_alternative<_after_second_expr_rec>(_popped)) {
        const expr &e1 = *std::get<_after_second_expr_rec>(_popped).e1;
        const expr &e2 = *std::get<_after_second_expr_rec>(_popped).e2;
        auto [e0, _, _, expr_rec_result] =
            std::move(std::get<_after_second_expr_rec>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_third_expr_rec{std::move(e0), &e1, &e2,
                                                  std::move(expr_rec_result),
                                                  std::move(_result)});
        _stack.emplace_back(_call{&e2});
      } else if (std::holds_alternative<_after_third_expr_rec>(_popped)) {
        const expr &e1 = *std::get<_after_third_expr_rec>(_popped).e1;
        const expr &e2 = *std::get<_after_third_expr_rec>(_popped).e2;
        auto [e0, _, _, expr_rec_result_0, expr_rec_result_1] =
            std::move(std::get<_after_third_expr_rec>(_popped));
        _stack.pop_back();
        _result = crane_any_cast<P>(
            f2(*e0, std::move(expr_rec_result_0), e1,
               std::move(expr_rec_result_1), e2, std::move(_result)));
      } else if (
                     std::holds_alternative<_after_first_expr_rec_in_PairE>(
                         _popped)) {
        const expr &e1 = *std::get<_after_first_expr_rec_in_PairE>(_popped).e1;
        auto [e0, _] =
            std::move(std::get<_after_first_expr_rec_in_PairE>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_expr_rec_in_PairE{std::move(e0), &e1,
                                                            std::move(_result)});
        _stack.emplace_back(_call{&e1});
      } else if (std::holds_alternative<_after_second_expr_rec_in_PairE>(
                     _popped)) {
        const expr &e1 = *std::get<_after_second_expr_rec_in_PairE>(_popped).e1;
        auto [e0, _, expr_rec_result] =
            std::move(std::get<_after_second_expr_rec_in_PairE>(_popped));
        _stack.pop_back();
        _result = crane_any_cast<P>(
            f3(*e0, std::move(expr_rec_result), e1, std::move(_result)));
      } else {
        auto [e0] = std::move(std::get<_after_expr_rec_in_FstE>(_popped));
        _stack.pop_back();
        _result = crane_any_cast<P>(f4(*e0, std::move(_result)));
      }
    }
    return _result;
  }

  static crane::obj eval(const expr &e);
  static inline const expr sample = expr::fste(
      expr::paire(expr::succe(expr::lit(UINT64_C(3))), expr::bl(true)));
  static inline const uint64_t run = crane::any_cast<uint64_t>(eval(sample));
};
