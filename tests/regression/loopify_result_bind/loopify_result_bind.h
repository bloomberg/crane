#pragma once
/// @file
/// Loopify decline, found extracting qedb with `Set Crane Loopify`: its
/// frontend and compiler (`Cli/Translate.v`'s `value_to_ir`, `Backend/Expr.v`'s
/// `compile_scalar`) recurse inside an error monad's bind, so each self-call
/// after the first sat in a continuation, and Loopify gave up:
/// `loopify: cannot linearise eval (a self-call survived the transform)`, an
/// error under `Set Crane Loopify Strict`. Fixed: in a loopified recursive
/// function, a call of a non-recursive definition one of whose arguments is a
/// closure calling the group is unfolded where that takes the call out of every
/// closure (`Core_passes.Specialize.unfold_continuations`), so
/// `bind (eval a) (fun x => ..)` is a match on `eval a` and each `eval` a frame
/// of the machine. Expected: `m = Some 6`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct LoopifyResultBind {
  struct expr {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Add {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct Bad {};

    using variant_t = std::variant<Lit, Add, Bad>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Add _v) : v_(std::move(_v)) {}

    explicit expr(Bad _v) : v_(_v) {}

    static expr lit(uint64_t a0) { return expr(Lit{a0}); }

    static expr add(crane::shared_child_slot<expr> a0,
                    crane::shared_child_slot<expr> a1) {
      return expr(Add{a0.take(), a1.take()});
    }

    static expr bad() { return expr(Bad{}); }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Add>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (std::holds_alternative<Bad>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Add>(&_v)) {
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

    expr(const expr &) = default;
    expr &operator=(const expr &) = default;
    expr(expr &&) = default;
    expr &operator=(expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P expr_rect(F &&lit, G &&add, P bad, const expr &e) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const expr *e;
    };

    struct _after_first_expr_rect {
      std::shared_ptr<expr> e0;
      const expr *e1;
    };

    struct _after_second_expr_rect {
      std::shared_ptr<expr> e0;
      const expr *e1;
      P expr_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_expr_rect, _after_second_expr_rect>;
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
          _result = lit(n);
        } else if (std::holds_alternative<expr::Add>(e.v())) {
          const auto &[e0, e1] = std::get<expr::Add>(e.v());
          _stack.emplace_back(_after_first_expr_rect{e0, e1.get()});
          _stack.emplace_back(_call{e0.get()});
        } else {
          _result = bad;
        }
      } else if (std::holds_alternative<_after_first_expr_rect>(_popped)) {
        const expr &e1 = *std::get<_after_first_expr_rect>(_popped).e1;
        auto [e0, _] = std::move(std::get<_after_first_expr_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_expr_rect{std::move(e0), &e1, std::move(_result)});
        _stack.emplace_back(_call{&e1});
      } else {
        const expr &e1 = *std::get<_after_second_expr_rect>(_popped).e1;
        auto [e0, _, expr_rect_result] =
            std::move(std::get<_after_second_expr_rect>(_popped));
        _stack.pop_back();
        _result = add(*e0, std::move(expr_rect_result), e1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P expr_rec(F &&lit, G &&add, P bad, const expr &e) {
    return expr_rect<P>(lit, add, std::move(bad), e);
  }

  template <typename A, typename B, typename F>
  static std::optional<B> bind(const std::optional<A> &r, F &&k) {
    if (r.has_value()) {
      const A &a = *r;
      return k(a);
    }
    return std::optional<B>();
  }

  static std::optional<uint64_t> eval(const expr &e);
  static inline const std::optional<uint64_t> m =
      eval(expr::add(expr::lit(1), expr::add(expr::lit(2), expr::lit(3))));
};
