#pragma once
/// @file
/// Crane bug (at 6c0d7e06d), native stack: under `Set Crane Loopify`, a mutual
/// fixpoint over a section variable is extracted as `_impl` lambdas over
/// `_self_` arguments inside one C++ function, whose calls to each other stay
/// native recursion. The same functions with the variable a parameter are
/// top-level functions with an explicit stack. At -O2 with an 8 MB stack: `t`
/// (`sec_query`): SIGSEGV past about 261,000 ANDs (32 bytes a level) `u`
/// (`par_query`): 2,000,000 ANDs run Expected: `t` runs as `u` does.
///
/// A model of qedb's `Sql/DomainCast.v` `casts_expr`, `casts_query`, whose
/// types have many more constructors, so wider frames: an AND chain in a query
/// with a CAST to a domain crashed past 654 terms, and past 353 once
/// `expression` had one more constructor. qedb's workaround is the parameter
/// form. `t n` and `u n` are `n + 1`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct SectionMutualNative {
  struct expr;
  struct query;

  struct expr {
    // TYPES
    struct ELit {
      uint64_t a0;
    };

    struct EAnd {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct ESub {
      std::shared_ptr<query> a0;
    };

    using variant_t = std::variant<ELit, EAnd, ESub>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(ELit _v) : v_(std::move(_v)) {}

    explicit expr(EAnd _v) : v_(std::move(_v)) {}

    explicit expr(ESub _v) : v_(std::move(_v)) {}

    static expr elit(uint64_t a0) { return expr(ELit{a0}); }

    static expr eand(crane::shared_child_slot<expr> a0,
                     crane::shared_child_slot<expr> a1) {
      return expr(EAnd{a0.take(), a1.take()});
    }

    static expr esub(query a0) {
      return expr(ESub{std::make_shared<query>(std::move(a0))});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<EAnd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<ESub>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<expr>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<query>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<query::QWhere>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
            }
          }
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

  struct query {
    // TYPES
    struct QTable {
      uint64_t a0;
    };

    struct QWhere {
      std::shared_ptr<expr> a0;
      std::shared_ptr<query> a1;
    };

    using variant_t = std::variant<QTable, QWhere>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    query() {}

    explicit query(QTable _v) : v_(std::move(_v)) {}

    explicit query(QWhere _v) : v_(std::move(_v)) {}

    static query qtable(uint64_t a0) { return query(QTable{a0}); }

    static query qwhere(expr a0, crane::shared_child_slot<query> a1) {
      return query(QWhere{std::make_shared<expr>(std::move(a0)), a1.take()});
    }

    // MANIPULATORS
    ~query() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<QWhere>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<query>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<expr>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<expr::EAnd>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<expr::ESub>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
              }
            }
          }
        }
      }
    }

    query(const query &) = default;
    query &operator=(const query &) = default;
    query(query &&) = default;
    query &operator=(query &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P expr_rect(F &&eLit, G &&eAnd, H &&eSub, const expr &e) {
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
    crane::nested_stack<_frame> _stack;
    _stack.emplace_back(_call{&e});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const expr &e = *std::get<_call>(_popped).e;
        _stack.pop_back();
        if (std::holds_alternative<expr::ELit>(e.v())) {
          const auto &[n] = std::get<expr::ELit>(e.v());
          _result = eLit(n);
        } else if (std::holds_alternative<expr::EAnd>(e.v())) {
          const auto &[e0, e1] = std::get<expr::EAnd>(e.v());
          _stack.emplace_back(_after_first_expr_rect{e0, e1.get()});
          _stack.emplace_back(_call{e0.get()});
        } else {
          const auto &[q] = std::get<expr::ESub>(e.v());
          _result = eSub(*q);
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
        _result =
            eAnd(*e0, std::move(expr_rect_result), e1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H>
  static P expr_rec(F &&eLit, G &&eAnd, H &&eSub, const expr &e) {
    return expr_rect<P>(eLit, eAnd, eSub, e);
  }

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P query_rect(F &&qTable, G &&qWhere, const query &q) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const query *q;
    };

    struct _after_query_rect {
      std::shared_ptr<expr> e;
      std::shared_ptr<query> q0;
    };

    using _frame = std::variant<_call, _after_query_rect>;
    P _result{};
    crane::nested_stack<_frame> _stack;
    _stack.emplace_back(_call{&q});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const query &q = *std::get<_call>(_popped).q;
        _stack.pop_back();
        if (std::holds_alternative<query::QTable>(q.v())) {
          const auto &[n] = std::get<query::QTable>(q.v());
          _result = qTable(n);
        } else {
          const auto &[e, q0] = std::get<query::QWhere>(q.v());
          _stack.emplace_back(_after_query_rect{e, q0});
          _stack.emplace_back(_call{q0.get()});
        }
      } else {
        auto [e, q0] = std::move(std::get<_after_query_rect>(_popped));
        _stack.pop_back();
        _result = qWhere(*e, *q0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P query_rec(F &&qTable, G &&qWhere, const query &q) {
    return query_rect<P>(qTable, qWhere, q);
  }

  static uint64_t sec_expr(const crane::fn<uint64_t(uint64_t)> &leaf,
                           const expr &e);
  static uint64_t sec_query(const crane::fn<uint64_t(uint64_t)> &leaf,
                            const query &q);
  static uint64_t par_expr(const crane::fn<uint64_t(uint64_t)> &leaf,
                           const expr &e);
  static uint64_t par_query(const crane::fn<uint64_t(uint64_t)> &leaf,
                            const query &q);
  static expr chain(uint64_t n, expr e);
  static uint64_t t(uint64_t n);
  static uint64_t u(uint64_t n);
};
