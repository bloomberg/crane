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

/// The recursive calls of a type-indexed family's recursor.
///
/// `expr_rect`'s C++ template spells its motive `T1` only in its result type,
/// so no argument deduces it. Its recursive calls wrote no template arguments,
/// leaving every one to deduction from the recursive argument, as for a nested
/// inductive, whose self-calls are at another instantiation; but `expr`'s C++
/// type takes no index, so the header compiled until the recursor was
/// instantiated, and then no call matched. The calls now write the motive.
struct RecursorSelfCallNoMotive {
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
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
      std::shared_ptr<expr> a2;
    };

    struct PairE {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct FstE {
      std::shared_ptr<expr> a0;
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

    static expr ite(crane::shared_child_slot<expr> a0,
                    crane::shared_child_slot<expr> a1,
                    crane::shared_child_slot<expr> a2) {
      return expr(Ite{a0.take(), a1.take(), a2.take()});
    }

    static expr paire(crane::shared_child_slot<expr> a0,
                      crane::shared_child_slot<expr> a1) {
      return expr(PairE{a0.take(), a1.take()});
    }

    static expr fste(crane::shared_child_slot<expr> a0) {
      return expr(FstE{a0.take()});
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
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<PairE>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<FstE>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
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
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
        }
        if (auto *_alt = std::get_if<PairE>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<FstE>(&_v)) {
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
  static P expr_rect(F &&lit0, G &&bl0, H &&succE0, I &&ite0, J &&pairE0,
                     K &&fstE0, const expr &e) {
    if (std::holds_alternative<expr::Lit>(e.v())) {
      const auto &[n] = std::get<expr::Lit>(e.v());
      return lit0(n);
    } else if (std::holds_alternative<expr::Bl>(e.v())) {
      const auto &[b] = std::get<expr::Bl>(e.v());
      return bl0(b);
    } else if (std::holds_alternative<expr::SuccE>(e.v())) {
      const auto &[e0] = std::get<expr::SuccE>(e.v());
      return succE0(*e0,
                    expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, *e0));
    } else if (std::holds_alternative<expr::Ite>(e.v())) {
      const auto &[e0, e1, e2] = std::get<expr::Ite>(e.v());
      return crane_any_cast<P>(
          ite0(*e0, expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, *e0),
               *e1, expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, *e1),
               *e2, expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, *e2)));
    } else if (std::holds_alternative<expr::PairE>(e.v())) {
      const auto &[e0, e1] = std::get<expr::PairE>(e.v());
      return crane_any_cast<P>(pairE0(
          *e0, expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, *e0), *e1,
          expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, *e1)));
    } else {
      const auto &[e0] = std::get<expr::FstE>(e.v());
      return crane_any_cast<P>(
          fstE0(*e0,
                expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, *e0)));
    }
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K>
  static P expr_rec(F &&lit0, G &&bl0, H &&succE0, I &&ite0, J &&pairE0,
                    K &&fstE0, const expr &e) {
    return expr_rect<P>(lit0, bl0, succE0, ite0, pairE0, fstE0, e);
  }

  static inline const expr sample = expr::fste(
      expr::paire(expr::succe(expr::lit(UINT64_C(3))), expr::bl(true)));
};
