#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct LoopifyExpr {
  /// Simple expression ADT with multiple recursive constructors.
  struct expr {
    // TYPES
    struct Val {
      uint64_t a0;
    };

    struct Succ {
      std::shared_ptr<expr> a0;
    };

    struct Add {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct Mul {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct Cond {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
      std::shared_ptr<expr> a2;
    };

    using variant_t = std::variant<Val, Succ, Add, Mul, Cond>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Val _v) : v_(std::move(_v)) {}

    explicit expr(Succ _v) : v_(std::move(_v)) {}

    explicit expr(Add _v) : v_(std::move(_v)) {}

    explicit expr(Mul _v) : v_(std::move(_v)) {}

    explicit expr(Cond _v) : v_(std::move(_v)) {}

    static expr val(uint64_t a0) { return expr(Val{a0}); }

    static expr succ(crane::shared_child_slot<expr> a0) {
      return expr(Succ{a0.take()});
    }

    static expr add(crane::shared_child_slot<expr> a0,
                    crane::shared_child_slot<expr> a1) {
      return expr(Add{a0.take(), a1.take()});
    }

    static expr mul(crane::shared_child_slot<expr> a0,
                    crane::shared_child_slot<expr> a1) {
      return expr(Mul{a0.take(), a1.take()});
    }

    static expr cond(crane::shared_child_slot<expr> a0,
                     crane::shared_child_slot<expr> a1,
                     crane::shared_child_slot<expr> a2) {
      return expr(Cond{a0.take(), a1.take(), a2.take()});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Val>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Succ>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Add>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Mul>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Cond>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Succ>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
        if (auto *_alt = std::get_if<Add>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<Mul>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<Cond>(&_v)) {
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

    /// `simplify e` performs algebraic simplification: Add(x, Val 0) = x,
    /// Add(Val 0, x) = x, Mul(x, Val 1) = x, Mul(Val 1, x) = x, Mul(_, Val 0) =
    /// Val 0, Mul(Val 0, _) = Val 0.
    expr simplify() const {
      const expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const expr *_self;
      };

      struct _after_simplify {};

      struct _after_first_simplify {
        const expr *e2;
      };

      struct _after_second_simplify {
        expr s1;
      };

      struct _after_second_simplify_in_Succ {
        expr s1;
      };

      struct _after_second_simplify_in_Add {
        expr s1;
      };

      struct _after_second_simplify_in_Mul {
        expr s1;
      };

      struct _after_second_simplify_in_Cond {
        expr s1;
      };

      struct _after_first_simplify_in_Mul {
        const expr *e2;
      };

      struct _after_second_simplify_in_S {
        uint64_t n;
      };

      struct _after_second_simplify_in_Succ_2 {
        expr s1;
      };

      struct _after_second_simplify_in_Add_2 {
        expr s1;
      };

      struct _after_second_simplify_in_Mul_2 {
        expr s1;
      };

      struct _after_second_simplify_in_Cond_2 {
        expr s1;
      };

      struct _after_first_simplify_in_Cond {
        const expr *t;
        const expr *e_;
      };

      struct _after_second_simplify_in_Cond_3 {
        const expr *e_;
        expr simplify_result;
      };

      struct _after_third_simplify {
        expr simplify_result_0;
        expr simplify_result_1;
      };

      using _frame =
          std::variant<
              _call, _after_simplify, _after_first_simplify,
              _after_second_simplify, _after_second_simplify_in_Succ,
              _after_second_simplify_in_Add, _after_second_simplify_in_Mul,
              _after_second_simplify_in_Cond, _after_first_simplify_in_Mul,
              _after_second_simplify_in_S, _after_second_simplify_in_Succ_2,
              _after_second_simplify_in_Add_2, _after_second_simplify_in_Mul_2,
              _after_second_simplify_in_Cond_2, _after_first_simplify_in_Cond,
              _after_second_simplify_in_Cond_3, _after_third_simplify>;
      expr _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Val>(_self->v())) {
            const auto &[n] = std::get<Val>(_self->v());
            _result = expr::val(n);
          } else if (std::holds_alternative<Succ>(_self->v())) {
            const auto &[e1] = std::get<Succ>(_self->v());
            _stack.emplace_back(_after_simplify{});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Add>(_self->v())) {
            const auto &[e1, e2] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_simplify{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Mul>(_self->v())) {
            const auto &[e1, e2] = std::get<Mul>(_self->v());
            _stack.emplace_back(_after_first_simplify_in_Mul{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else {
            const auto &[c, t, e_] = std::get<Cond>(_self->v());
            _stack.emplace_back(
                _after_first_simplify_in_Cond{t.get(), e_.get()});
            _stack.emplace_back(_call{c.get()});
          }
        } else if (std::holds_alternative<_after_simplify>(_popped)) {
          _stack.pop_back();
          _result = expr::succ(std::move(_result));
        } else if (std::holds_alternative<_after_first_simplify>(_popped)) {
          auto [e2_ptr] = std::move(std::get<_after_first_simplify>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          expr _tmp7 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp7.v())) {
            const auto &[n] = std::get<Val>(_tmp7.v());
            if (n != 0) {
              uint64_t n0 = n - 1;
              _stack.emplace_back(_after_second_simplify{expr::val(n0 + 1)});
            }
            _stack.emplace_back(_call{e2_ptr});
          } else if (std::holds_alternative<Succ>(_tmp7.v())) {
            const auto &[e0] = std::get<Succ>(_tmp7.v());
            _stack.emplace_back(_after_second_simplify_in_Succ{
                expr::succ(crane::shared_child(e0))});
            _stack.emplace_back(_call{e2_ptr});
          } else if (std::holds_alternative<Add>(_tmp7.v())) {
            const auto &[e0, e3] = std::get<Add>(_tmp7.v());
            _stack.emplace_back(_after_second_simplify_in_Add{
                expr::add(crane::shared_child(e0), crane::shared_child(e3))});
            _stack.emplace_back(_call{e2_ptr});
          } else if (std::holds_alternative<Mul>(_tmp7.v())) {
            const auto &[e0, e3] = std::get<Mul>(_tmp7.v());
            _stack.emplace_back(_after_second_simplify_in_Mul{
                expr::mul(crane::shared_child(e0), crane::shared_child(e3))});
            _stack.emplace_back(_call{e2_ptr});
          } else {
            const auto &[e0, e3, e4] = std::get<Cond>(_tmp7.v());
            _stack.emplace_back(_after_second_simplify_in_Cond{
                expr::cond(crane::shared_child(e0), crane::shared_child(e3),
                           crane::shared_child(e4))});
            _stack.emplace_back(_call{e2_ptr});
          }
        } else if (std::holds_alternative<_after_second_simplify>(_popped)) {
          auto [s1] = std::move(std::get<_after_second_simplify>(_popped));
          _stack.pop_back();
          expr _tmp2 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp2.v())) {
            const auto &[n1] = std::get<Val>(_tmp2.v());
            if (n1 == 0) {
              _result = std::move(s1);
            } else {
              uint64_t n2 = n1 - 1;
              _result = expr::add(std::move(s1), expr::val(n2 + 1));
            }
          } else if (std::holds_alternative<Succ>(_tmp2.v())) {
            const auto &[e0] = std::get<Succ>(_tmp2.v());
            _result =
                expr::add(std::move(s1), expr::succ(crane::shared_child(e0)));
          } else if (std::holds_alternative<Add>(_tmp2.v())) {
            const auto &[e0, e3] = std::get<Add>(_tmp2.v());
            _result =
                expr::add(std::move(s1), expr::add(crane::shared_child(e0),
                                                   crane::shared_child(e3)));
          } else if (std::holds_alternative<Mul>(_tmp2.v())) {
            const auto &[e0, e3] = std::get<Mul>(_tmp2.v());
            _result =
                expr::add(std::move(s1), expr::mul(crane::shared_child(e0),
                                                   crane::shared_child(e3)));
          } else {
            const auto &[e0, e3, e4] = std::get<Cond>(_tmp2.v());
            _result =
                expr::add(std::move(s1), expr::cond(crane::shared_child(e0),
                                                    crane::shared_child(e3),
                                                    crane::shared_child(e4)));
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Succ>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Succ>(_popped));
          _stack.pop_back();
          expr _tmp3 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp3.v())) {
            const auto &[n] = std::get<Val>(_tmp3.v());
            if (n == 0) {
              _result = std::move(s1);
            } else {
              uint64_t n0 = n - 1;
              _result = expr::add(std::move(s1), expr::val(n0 + 1));
            }
          } else if (std::holds_alternative<Succ>(_tmp3.v())) {
            const auto &[e3] = std::get<Succ>(_tmp3.v());
            _result =
                expr::add(std::move(s1), expr::succ(crane::shared_child(e3)));
          } else if (std::holds_alternative<Add>(_tmp3.v())) {
            const auto &[e3, e4] = std::get<Add>(_tmp3.v());
            _result =
                expr::add(std::move(s1), expr::add(crane::shared_child(e3),
                                                   crane::shared_child(e4)));
          } else if (std::holds_alternative<Mul>(_tmp3.v())) {
            const auto &[e3, e4] = std::get<Mul>(_tmp3.v());
            _result =
                expr::add(std::move(s1), expr::mul(crane::shared_child(e3),
                                                   crane::shared_child(e4)));
          } else {
            const auto &[e3, e4, e5] = std::get<Cond>(_tmp3.v());
            _result =
                expr::add(std::move(s1), expr::cond(crane::shared_child(e3),
                                                    crane::shared_child(e4),
                                                    crane::shared_child(e5)));
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Add>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Add>(_popped));
          _stack.pop_back();
          expr _tmp4 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp4.v())) {
            const auto &[n] = std::get<Val>(_tmp4.v());
            if (n == 0) {
              _result = std::move(s1);
            } else {
              uint64_t n0 = n - 1;
              _result = expr::add(std::move(s1), expr::val(n0 + 1));
            }
          } else if (std::holds_alternative<Succ>(_tmp4.v())) {
            const auto &[e4] = std::get<Succ>(_tmp4.v());
            _result =
                expr::add(std::move(s1), expr::succ(crane::shared_child(e4)));
          } else if (std::holds_alternative<Add>(_tmp4.v())) {
            const auto &[e4, e5] = std::get<Add>(_tmp4.v());
            _result =
                expr::add(std::move(s1), expr::add(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else if (std::holds_alternative<Mul>(_tmp4.v())) {
            const auto &[e4, e5] = std::get<Mul>(_tmp4.v());
            _result =
                expr::add(std::move(s1), expr::mul(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else {
            const auto &[e4, e5, e6] = std::get<Cond>(_tmp4.v());
            _result =
                expr::add(std::move(s1), expr::cond(crane::shared_child(e4),
                                                    crane::shared_child(e5),
                                                    crane::shared_child(e6)));
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Mul>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Mul>(_popped));
          _stack.pop_back();
          expr _tmp5 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp5.v())) {
            const auto &[n] = std::get<Val>(_tmp5.v());
            if (n == 0) {
              _result = std::move(s1);
            } else {
              uint64_t n0 = n - 1;
              _result = expr::add(std::move(s1), expr::val(n0 + 1));
            }
          } else if (std::holds_alternative<Succ>(_tmp5.v())) {
            const auto &[e4] = std::get<Succ>(_tmp5.v());
            _result =
                expr::add(std::move(s1), expr::succ(crane::shared_child(e4)));
          } else if (std::holds_alternative<Add>(_tmp5.v())) {
            const auto &[e4, e5] = std::get<Add>(_tmp5.v());
            _result =
                expr::add(std::move(s1), expr::add(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else if (std::holds_alternative<Mul>(_tmp5.v())) {
            const auto &[e4, e5] = std::get<Mul>(_tmp5.v());
            _result =
                expr::add(std::move(s1), expr::mul(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else {
            const auto &[e4, e5, e6] = std::get<Cond>(_tmp5.v());
            _result =
                expr::add(std::move(s1), expr::cond(crane::shared_child(e4),
                                                    crane::shared_child(e5),
                                                    crane::shared_child(e6)));
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Cond>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Cond>(_popped));
          _stack.pop_back();
          expr _tmp6 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp6.v())) {
            const auto &[n] = std::get<Val>(_tmp6.v());
            if (n == 0) {
              _result = std::move(s1);
            } else {
              uint64_t n0 = n - 1;
              _result = expr::add(std::move(s1), expr::val(n0 + 1));
            }
          } else if (std::holds_alternative<Succ>(_tmp6.v())) {
            const auto &[e5] = std::get<Succ>(_tmp6.v());
            _result =
                expr::add(std::move(s1), expr::succ(crane::shared_child(e5)));
          } else if (std::holds_alternative<Add>(_tmp6.v())) {
            const auto &[e5, e6] = std::get<Add>(_tmp6.v());
            _result =
                expr::add(std::move(s1), expr::add(crane::shared_child(e5),
                                                   crane::shared_child(e6)));
          } else if (std::holds_alternative<Mul>(_tmp6.v())) {
            const auto &[e5, e6] = std::get<Mul>(_tmp6.v());
            _result =
                expr::add(std::move(s1), expr::mul(crane::shared_child(e5),
                                                   crane::shared_child(e6)));
          } else {
            const auto &[e5, e6, e7] = std::get<Cond>(_tmp6.v());
            _result =
                expr::add(std::move(s1), expr::cond(crane::shared_child(e5),
                                                    crane::shared_child(e6),
                                                    crane::shared_child(e7)));
          }
        } else if (
                       std::holds_alternative<_after_first_simplify_in_Mul>(
                           _popped)) {
          auto [e2_ptr] =
              std::move(std::get<_after_first_simplify_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          expr _tmp13 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp13.v())) {
            const auto &[n] = std::get<Val>(_tmp13.v());
            if (n == 0) {
              _result = expr::val(0);
            } else {
              _stack.emplace_back(_after_second_simplify_in_S{n});
              _stack.emplace_back(_call{e2_ptr});
            }
          } else if (std::holds_alternative<Succ>(_tmp13.v())) {
            const auto &[e0] = std::get<Succ>(_tmp13.v());
            _stack.emplace_back(_after_second_simplify_in_Succ_2{
                expr::succ(crane::shared_child(e0))});
            _stack.emplace_back(_call{e2_ptr});
          } else if (std::holds_alternative<Add>(_tmp13.v())) {
            const auto &[e0, e3] = std::get<Add>(_tmp13.v());
            _stack.emplace_back(_after_second_simplify_in_Add_2{
                expr::add(crane::shared_child(e0), crane::shared_child(e3))});
            _stack.emplace_back(_call{e2_ptr});
          } else if (std::holds_alternative<Mul>(_tmp13.v())) {
            const auto &[e0, e3] = std::get<Mul>(_tmp13.v());
            _stack.emplace_back(_after_second_simplify_in_Mul_2{
                expr::mul(crane::shared_child(e0), crane::shared_child(e3))});
            _stack.emplace_back(_call{e2_ptr});
          } else {
            const auto &[e0, e3, e4] = std::get<Cond>(_tmp13.v());
            _stack.emplace_back(_after_second_simplify_in_Cond_2{
                expr::cond(crane::shared_child(e0), crane::shared_child(e3),
                           crane::shared_child(e4))});
            _stack.emplace_back(_call{e2_ptr});
          }
        } else if (std::holds_alternative<_after_second_simplify_in_S>(_popped)) {
          auto [n] = std::move(std::get<_after_second_simplify_in_S>(_popped));
          _stack.pop_back();
          expr _tmp8 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp8.v())) {
            const auto &[n0] = std::get<Val>(_tmp8.v());
            if (n0 == 0) {
              _result = expr::val(0);
            } else {
              uint64_t n1 = n0 - 1;
              expr s2 = expr::val(n1 + 1);
              if (n == UINT64_C(1)) {
                _result = std::move(s2);
              } else {
                _result = expr::mul(expr::val(n), std::move(s2));
              }
            }
          } else if (std::holds_alternative<Succ>(_tmp8.v())) {
            const auto &[e0] = std::get<Succ>(_tmp8.v());
            expr s2 = expr::succ(crane::shared_child(e0));
            if (n == UINT64_C(1)) {
              _result = std::move(s2);
            } else {
              _result = expr::mul(expr::val(n), std::move(s2));
            }
          } else if (std::holds_alternative<Add>(_tmp8.v())) {
            const auto &[e0, e3] = std::get<Add>(_tmp8.v());
            expr s2 =
                expr::add(crane::shared_child(e0), crane::shared_child(e3));
            if (n == UINT64_C(1)) {
              _result = std::move(s2);
            } else {
              _result = expr::mul(expr::val(n), std::move(s2));
            }
          } else if (std::holds_alternative<Mul>(_tmp8.v())) {
            const auto &[e0, e3] = std::get<Mul>(_tmp8.v());
            expr s2 =
                expr::mul(crane::shared_child(e0), crane::shared_child(e3));
            if (n == UINT64_C(1)) {
              _result = std::move(s2);
            } else {
              _result = expr::mul(expr::val(n), std::move(s2));
            }
          } else {
            const auto &[e0, e3, e4] = std::get<Cond>(_tmp8.v());
            expr s2 =
                expr::cond(crane::shared_child(e0), crane::shared_child(e3),
                           crane::shared_child(e4));
            if (n == UINT64_C(1)) {
              _result = std::move(s2);
            } else {
              _result = expr::mul(expr::val(n), std::move(s2));
            }
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Succ_2>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Succ_2>(_popped));
          _stack.pop_back();
          expr _tmp9 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp9.v())) {
            const auto &[n] = std::get<Val>(_tmp9.v());
            if (n == 0) {
              _result = expr::val(0);
            } else if (n == 1) {
              _result = std::move(s1);
            } else {
              _result = expr::mul(std::move(s1), expr::val(std::move(n)));
            }
          } else if (std::holds_alternative<Succ>(_tmp9.v())) {
            const auto &[e3] = std::get<Succ>(_tmp9.v());
            _result =
                expr::mul(std::move(s1), expr::succ(crane::shared_child(e3)));
          } else if (std::holds_alternative<Add>(_tmp9.v())) {
            const auto &[e3, e4] = std::get<Add>(_tmp9.v());
            _result =
                expr::mul(std::move(s1), expr::add(crane::shared_child(e3),
                                                   crane::shared_child(e4)));
          } else if (std::holds_alternative<Mul>(_tmp9.v())) {
            const auto &[e3, e4] = std::get<Mul>(_tmp9.v());
            _result =
                expr::mul(std::move(s1), expr::mul(crane::shared_child(e3),
                                                   crane::shared_child(e4)));
          } else {
            const auto &[e3, e4, e5] = std::get<Cond>(_tmp9.v());
            _result =
                expr::mul(std::move(s1), expr::cond(crane::shared_child(e3),
                                                    crane::shared_child(e4),
                                                    crane::shared_child(e5)));
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Add_2>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Add_2>(_popped));
          _stack.pop_back();
          expr _tmp10 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp10.v())) {
            const auto &[n] = std::get<Val>(_tmp10.v());
            if (n == 0) {
              _result = expr::val(0);
            } else if (n == 1) {
              _result = std::move(s1);
            } else {
              _result = expr::mul(std::move(s1), expr::val(std::move(n)));
            }
          } else if (std::holds_alternative<Succ>(_tmp10.v())) {
            const auto &[e4] = std::get<Succ>(_tmp10.v());
            _result =
                expr::mul(std::move(s1), expr::succ(crane::shared_child(e4)));
          } else if (std::holds_alternative<Add>(_tmp10.v())) {
            const auto &[e4, e5] = std::get<Add>(_tmp10.v());
            _result =
                expr::mul(std::move(s1), expr::add(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else if (std::holds_alternative<Mul>(_tmp10.v())) {
            const auto &[e4, e5] = std::get<Mul>(_tmp10.v());
            _result =
                expr::mul(std::move(s1), expr::mul(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else {
            const auto &[e4, e5, e6] = std::get<Cond>(_tmp10.v());
            _result =
                expr::mul(std::move(s1), expr::cond(crane::shared_child(e4),
                                                    crane::shared_child(e5),
                                                    crane::shared_child(e6)));
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Mul_2>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Mul_2>(_popped));
          _stack.pop_back();
          expr _tmp11 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp11.v())) {
            const auto &[n] = std::get<Val>(_tmp11.v());
            if (n == 0) {
              _result = expr::val(0);
            } else if (n == 1) {
              _result = std::move(s1);
            } else {
              _result = expr::mul(std::move(s1), expr::val(std::move(n)));
            }
          } else if (std::holds_alternative<Succ>(_tmp11.v())) {
            const auto &[e4] = std::get<Succ>(_tmp11.v());
            _result =
                expr::mul(std::move(s1), expr::succ(crane::shared_child(e4)));
          } else if (std::holds_alternative<Add>(_tmp11.v())) {
            const auto &[e4, e5] = std::get<Add>(_tmp11.v());
            _result =
                expr::mul(std::move(s1), expr::add(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else if (std::holds_alternative<Mul>(_tmp11.v())) {
            const auto &[e4, e5] = std::get<Mul>(_tmp11.v());
            _result =
                expr::mul(std::move(s1), expr::mul(crane::shared_child(e4),
                                                   crane::shared_child(e5)));
          } else {
            const auto &[e4, e5, e6] = std::get<Cond>(_tmp11.v());
            _result =
                expr::mul(std::move(s1), expr::cond(crane::shared_child(e4),
                                                    crane::shared_child(e5),
                                                    crane::shared_child(e6)));
          }
        } else if (std::holds_alternative<_after_second_simplify_in_Cond_2>(
                       _popped)) {
          auto [s1] =
              std::move(std::get<_after_second_simplify_in_Cond_2>(_popped));
          _stack.pop_back();
          expr _tmp12 = std::move(_result);
          if (std::holds_alternative<Val>(_tmp12.v())) {
            const auto &[n] = std::get<Val>(_tmp12.v());
            if (n == 0) {
              _result = expr::val(0);
            } else if (n == 1) {
              _result = std::move(s1);
            } else {
              _result = expr::mul(std::move(s1), expr::val(std::move(n)));
            }
          } else if (std::holds_alternative<Succ>(_tmp12.v())) {
            const auto &[e5] = std::get<Succ>(_tmp12.v());
            _result =
                expr::mul(std::move(s1), expr::succ(crane::shared_child(e5)));
          } else if (std::holds_alternative<Add>(_tmp12.v())) {
            const auto &[e5, e6] = std::get<Add>(_tmp12.v());
            _result =
                expr::mul(std::move(s1), expr::add(crane::shared_child(e5),
                                                   crane::shared_child(e6)));
          } else if (std::holds_alternative<Mul>(_tmp12.v())) {
            const auto &[e5, e6] = std::get<Mul>(_tmp12.v());
            _result =
                expr::mul(std::move(s1), expr::mul(crane::shared_child(e5),
                                                   crane::shared_child(e6)));
          } else {
            const auto &[e5, e6, e7] = std::get<Cond>(_tmp12.v());
            _result =
                expr::mul(std::move(s1), expr::cond(crane::shared_child(e5),
                                                    crane::shared_child(e6),
                                                    crane::shared_child(e7)));
          }
        } else if (std::holds_alternative<_after_first_simplify_in_Cond>(
                       _popped)) {
          const expr &e_ = *std::get<_after_first_simplify_in_Cond>(_popped).e_;
          auto [t_ptr, _] =
              std::move(std::get<_after_first_simplify_in_Cond>(_popped));
          _stack.pop_back();
          const expr &t = *t_ptr;
          _stack.emplace_back(
              _after_second_simplify_in_Cond_3{&e_, std::move(_result)});
          _stack.emplace_back(_call{t_ptr});
        } else if (std::holds_alternative<_after_second_simplify_in_Cond_3>(
                       _popped)) {
          auto [e_ptr_, simplify_result] =
              std::move(std::get<_after_second_simplify_in_Cond_3>(_popped));
          _stack.pop_back();
          const expr &e_ = *e_ptr_;
          _stack.emplace_back(_after_third_simplify{std::move(simplify_result),
                                                    std::move(_result)});
          _stack.emplace_back(_call{e_ptr_});
        } else {
          auto [simplify_result_0, simplify_result_1] =
              std::move(std::get<_after_third_simplify>(_popped));
          _stack.pop_back();
          _result =
              expr::cond(std::move(simplify_result_0),
                         std::move(simplify_result_1), std::move(_result));
        }
      }
      return _result;
    }

    /// `size e` counts total number of nodes.
    uint64_t size() const {
      const expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const expr *_self;
      };

      struct _after_size {};

      struct _after_first_size {
        const expr *e2;
      };

      struct _after_second_size {
        uint64_t size_result;
      };

      struct _after_first_size_in_Mul {
        const expr *e2;
      };

      struct _after_second_size_in_Mul {
        uint64_t size_result;
      };

      struct _after_first_size_in_Cond {
        const expr *t;
        const expr *e_;
      };

      struct _after_second_size_in_Cond {
        const expr *e_;
        uint64_t size_result;
      };

      struct _after_third_size {
        uint64_t size_result_0;
        uint64_t size_result_1;
      };

      using _frame =
          std::variant<_call, _after_size, _after_first_size,
                       _after_second_size, _after_first_size_in_Mul,
                       _after_second_size_in_Mul, _after_first_size_in_Cond,
                       _after_second_size_in_Cond, _after_third_size>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Val>(_self->v())) {
            _result = 1;
          } else if (std::holds_alternative<Succ>(_self->v())) {
            const auto &[e1] = std::get<Succ>(_self->v());
            _stack.emplace_back(_after_size{});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Add>(_self->v())) {
            const auto &[e1, e2] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_size{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Mul>(_self->v())) {
            const auto &[e1, e2] = std::get<Mul>(_self->v());
            _stack.emplace_back(_after_first_size_in_Mul{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else {
            const auto &[c, t, e_] = std::get<Cond>(_self->v());
            _stack.emplace_back(_after_first_size_in_Cond{t.get(), e_.get()});
            _stack.emplace_back(_call{c.get()});
          }
        } else if (std::holds_alternative<_after_size>(_popped)) {
          _stack.pop_back();
          ++_result;
        } else if (std::holds_alternative<_after_first_size>(_popped)) {
          auto [e2_ptr] = std::move(std::get<_after_first_size>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_size{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_size>(_popped)) {
          auto [size_result] = std::move(std::get<_after_second_size>(_popped));
          _stack.pop_back();
          _result = size_result + _result + 1;
        } else if (std::holds_alternative<_after_first_size_in_Mul>(_popped)) {
          auto [e2_ptr] =
              std::move(std::get<_after_first_size_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_size_in_Mul{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_size_in_Mul>(_popped)) {
          auto [size_result] =
              std::move(std::get<_after_second_size_in_Mul>(_popped));
          _stack.pop_back();
          _result = size_result + _result + 1;
        } else if (std::holds_alternative<_after_first_size_in_Cond>(_popped)) {
          const expr &e_ = *std::get<_after_first_size_in_Cond>(_popped).e_;
          auto [t_ptr, _] =
              std::move(std::get<_after_first_size_in_Cond>(_popped));
          _stack.pop_back();
          const expr &t = *t_ptr;
          _stack.emplace_back(_after_second_size_in_Cond{&e_, _result});
          _stack.emplace_back(_call{t_ptr});
        } else if (std::holds_alternative<_after_second_size_in_Cond>(_popped)) {
          auto [e_ptr_, size_result] =
              std::move(std::get<_after_second_size_in_Cond>(_popped));
          _stack.pop_back();
          const expr &e_ = *e_ptr_;
          _stack.emplace_back(_after_third_size{size_result, _result});
          _stack.emplace_back(_call{e_ptr_});
        } else {
          auto [size_result_0, size_result_1] =
              std::move(std::get<_after_third_size>(_popped));
          _stack.pop_back();
          _result = size_result_0 + (size_result_1 + _result) + 1;
        }
      }
      return _result;
    }

    /// `count_vals e` counts the number of Val nodes.
    uint64_t count_vals() const {
      const expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const expr *_self;
      };

      struct _after_first_count_vals {
        const expr *e2;
      };

      struct _after_second_count_vals {
        uint64_t count_vals_result;
      };

      struct _after_first_count_vals_in_Mul {
        const expr *e2;
      };

      struct _after_second_count_vals_in_Mul {
        uint64_t count_vals_result;
      };

      struct _after_first_count_vals_in_Cond {
        const expr *t;
        const expr *e_;
      };

      struct _after_second_count_vals_in_Cond {
        const expr *e_;
        uint64_t count_vals_result;
      };

      struct _after_third_count_vals {
        uint64_t count_vals_result_0;
        uint64_t count_vals_result_1;
      };

      using _frame = std::variant<
          _call, _after_first_count_vals, _after_second_count_vals,
          _after_first_count_vals_in_Mul, _after_second_count_vals_in_Mul,
          _after_first_count_vals_in_Cond, _after_second_count_vals_in_Cond,
          _after_third_count_vals>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Val>(_self->v())) {
            _result = 1;
          } else if (std::holds_alternative<Succ>(_self->v())) {
            const auto &[e1] = std::get<Succ>(_self->v());
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Add>(_self->v())) {
            const auto &[e1, e2] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_count_vals{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Mul>(_self->v())) {
            const auto &[e1, e2] = std::get<Mul>(_self->v());
            _stack.emplace_back(_after_first_count_vals_in_Mul{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else {
            const auto &[c, t, e_] = std::get<Cond>(_self->v());
            _stack.emplace_back(
                _after_first_count_vals_in_Cond{t.get(), e_.get()});
            _stack.emplace_back(_call{c.get()});
          }
        } else if (std::holds_alternative<_after_first_count_vals>(_popped)) {
          auto [e2_ptr] = std::move(std::get<_after_first_count_vals>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_count_vals{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_count_vals>(_popped)) {
          auto [count_vals_result] =
              std::move(std::get<_after_second_count_vals>(_popped));
          _stack.pop_back();
          _result = count_vals_result + _result;
        } else if (std::holds_alternative<_after_first_count_vals_in_Mul>(
                       _popped)) {
          auto [e2_ptr] =
              std::move(std::get<_after_first_count_vals_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_count_vals_in_Mul{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_count_vals_in_Mul>(
                       _popped)) {
          auto [count_vals_result] =
              std::move(std::get<_after_second_count_vals_in_Mul>(_popped));
          _stack.pop_back();
          _result = count_vals_result + _result;
        } else if (std::holds_alternative<_after_first_count_vals_in_Cond>(
                       _popped)) {
          const expr &e_ =
              *std::get<_after_first_count_vals_in_Cond>(_popped).e_;
          auto [t_ptr, _] =
              std::move(std::get<_after_first_count_vals_in_Cond>(_popped));
          _stack.pop_back();
          const expr &t = *t_ptr;
          _stack.emplace_back(_after_second_count_vals_in_Cond{&e_, _result});
          _stack.emplace_back(_call{t_ptr});
        } else if (std::holds_alternative<_after_second_count_vals_in_Cond>(
                       _popped)) {
          auto [e_ptr_, count_vals_result] =
              std::move(std::get<_after_second_count_vals_in_Cond>(_popped));
          _stack.pop_back();
          const expr &e_ = *e_ptr_;
          _stack.emplace_back(
              _after_third_count_vals{count_vals_result, _result});
          _stack.emplace_back(_call{e_ptr_});
        } else {
          auto [count_vals_result_0, count_vals_result_1] =
              std::move(std::get<_after_third_count_vals>(_popped));
          _stack.pop_back();
          _result = count_vals_result_0 + (count_vals_result_1 + _result);
        }
      }
      return _result;
    }

    /// `depth e` computes expression depth.
    uint64_t depth() const {
      const expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const expr *_self;
      };

      struct _after_depth {};

      struct _after_first_depth {
        const expr *e2;
      };

      struct _after_second_depth {
        uint64_t depth_result;
      };

      struct _after_first_depth_in_Mul {
        const expr *e2;
      };

      struct _after_second_depth_in_Mul {
        uint64_t depth_result;
      };

      struct _after_first_depth_in_Cond {
        const expr *t;
        const expr *e_;
      };

      struct _after_second_depth_in_Cond {
        const expr *e_;
        uint64_t depth_result;
      };

      struct _after_third_depth {
        uint64_t depth_result_0;
        uint64_t depth_result_1;
      };

      using _frame =
          std::variant<_call, _after_depth, _after_first_depth,
                       _after_second_depth, _after_first_depth_in_Mul,
                       _after_second_depth_in_Mul, _after_first_depth_in_Cond,
                       _after_second_depth_in_Cond, _after_third_depth>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Val>(_self->v())) {
            _result = 0;
          } else if (std::holds_alternative<Succ>(_self->v())) {
            const auto &[e1] = std::get<Succ>(_self->v());
            _stack.emplace_back(_after_depth{});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Add>(_self->v())) {
            const auto &[e1, e2] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_depth{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Mul>(_self->v())) {
            const auto &[e1, e2] = std::get<Mul>(_self->v());
            _stack.emplace_back(_after_first_depth_in_Mul{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else {
            const auto &[c, t, e_] = std::get<Cond>(_self->v());
            _stack.emplace_back(_after_first_depth_in_Cond{t.get(), e_.get()});
            _stack.emplace_back(_call{c.get()});
          }
        } else if (std::holds_alternative<_after_depth>(_popped)) {
          _stack.pop_back();
          ++_result;
        } else if (std::holds_alternative<_after_first_depth>(_popped)) {
          auto [e2_ptr] = std::move(std::get<_after_first_depth>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_depth{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_depth>(_popped)) {
          auto [depth_result] =
              std::move(std::get<_after_second_depth>(_popped));
          _stack.pop_back();
          _result = std::max(depth_result, _result) + 1;
        } else if (std::holds_alternative<_after_first_depth_in_Mul>(_popped)) {
          auto [e2_ptr] =
              std::move(std::get<_after_first_depth_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_depth_in_Mul{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_depth_in_Mul>(_popped)) {
          auto [depth_result] =
              std::move(std::get<_after_second_depth_in_Mul>(_popped));
          _stack.pop_back();
          _result = std::max(depth_result, _result) + 1;
        } else if (std::holds_alternative<_after_first_depth_in_Cond>(_popped)) {
          const expr &e_ = *std::get<_after_first_depth_in_Cond>(_popped).e_;
          auto [t_ptr, _] =
              std::move(std::get<_after_first_depth_in_Cond>(_popped));
          _stack.pop_back();
          const expr &t = *t_ptr;
          _stack.emplace_back(_after_second_depth_in_Cond{&e_, _result});
          _stack.emplace_back(_call{t_ptr});
        } else if (std::holds_alternative<_after_second_depth_in_Cond>(_popped)) {
          auto [e_ptr_, depth_result] =
              std::move(std::get<_after_second_depth_in_Cond>(_popped));
          _stack.pop_back();
          const expr &e_ = *e_ptr_;
          _stack.emplace_back(_after_third_depth{depth_result, _result});
          _stack.emplace_back(_call{e_ptr_});
        } else {
          auto [depth_result_0, depth_result_1] =
              std::move(std::get<_after_third_depth>(_popped));
          _stack.pop_back();
          _result =
              std::max(depth_result_0, std::max(depth_result_1, _result)) + 1;
        }
      }
      return _result;
    }

    /// `eval e` evaluates an expression. Multi-constructor recursion.
    uint64_t eval() const {
      const expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const expr *_self;
      };

      struct _after_eval {};

      struct _after_first_eval {
        const expr *e2;
      };

      struct _after_second_eval {
        uint64_t eval_result;
      };

      struct _after_first_eval_in_Mul {
        const expr *e2;
      };

      struct _after_second_eval_in_Mul {
        uint64_t eval_result;
      };

      struct _after_first_eval_in_Cond {
        const expr *then_;
        const expr *else_;
      };

      using _frame =
          std::variant<_call, _after_eval, _after_first_eval,
                       _after_second_eval, _after_first_eval_in_Mul,
                       _after_second_eval_in_Mul, _after_first_eval_in_Cond>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Val>(_self->v())) {
            const auto &[n] = std::get<Val>(_self->v());
            _result = std::move(n);
          } else if (std::holds_alternative<Succ>(_self->v())) {
            const auto &[e1] = std::get<Succ>(_self->v());
            _stack.emplace_back(_after_eval{});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Add>(_self->v())) {
            const auto &[e1, e2] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_eval{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else if (std::holds_alternative<Mul>(_self->v())) {
            const auto &[e1, e2] = std::get<Mul>(_self->v());
            _stack.emplace_back(_after_first_eval_in_Mul{e2.get()});
            _stack.emplace_back(_call{e1.get()});
          } else {
            const auto &[cond, then_, else_] = std::get<Cond>(_self->v());
            _stack.emplace_back(
                _after_first_eval_in_Cond{then_.get(), else_.get()});
            _stack.emplace_back(_call{cond.get()});
          }
        } else if (std::holds_alternative<_after_eval>(_popped)) {
          _stack.pop_back();
          ++_result;
        } else if (std::holds_alternative<_after_first_eval>(_popped)) {
          auto [e2_ptr] = std::move(std::get<_after_first_eval>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_eval{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_eval>(_popped)) {
          auto [eval_result] = std::move(std::get<_after_second_eval>(_popped));
          _stack.pop_back();
          _result = eval_result + _result;
        } else if (std::holds_alternative<_after_first_eval_in_Mul>(_popped)) {
          auto [e2_ptr] =
              std::move(std::get<_after_first_eval_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_second_eval_in_Mul{_result});
          _stack.emplace_back(_call{e2_ptr});
        } else if (std::holds_alternative<_after_second_eval_in_Mul>(_popped)) {
          auto [eval_result] =
              std::move(std::get<_after_second_eval_in_Mul>(_popped));
          _stack.pop_back();
          _result = eval_result * _result;
        } else {
          auto [then_ptr_, else_ptr_] =
              std::move(std::get<_after_first_eval_in_Cond>(_popped));
          _stack.pop_back();
          const expr &then_ = *then_ptr_;
          const expr &else_ = *else_ptr_;
          if (0 < _result) {
            _stack.emplace_back(_call{then_ptr_});
          } else {
            _stack.emplace_back(_call{else_ptr_});
          }
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J>
    P expr_rec(F &&val, G &&succ, H &&add, I &&mul, J &&cond) const {
      return this->template expr_rect<P>(val, succ, add, mul, cond);
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P expr_rect(F &&val, G &&succ, H &&add, I &&mul, J &&cond) const {
      const expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const expr *_self;
      };

      struct _after_expr_rect {
        std::shared_ptr<expr> e0;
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

      struct _after_first_expr_rect_in_Mul {
        std::shared_ptr<expr> e0;
        const expr *e1;
      };

      struct _after_second_expr_rect_in_Mul {
        std::shared_ptr<expr> e0;
        const expr *e1;
        P expr_rect_result;
      };

      struct _after_first_expr_rect_in_Cond {
        std::shared_ptr<expr> e0;
        const expr *e1;
        const expr *e2;
      };

      struct _after_second_expr_rect_in_Cond {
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

      using _frame = std::variant<
          _call, _after_expr_rect, _after_first_expr_rect,
          _after_second_expr_rect, _after_first_expr_rect_in_Mul,
          _after_second_expr_rect_in_Mul, _after_first_expr_rect_in_Cond,
          _after_second_expr_rect_in_Cond, _after_third_expr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Val>(_self->v())) {
            const auto &[n] = std::get<Val>(_self->v());
            _result = val(n);
          } else if (std::holds_alternative<Succ>(_self->v())) {
            const auto &[e0] = std::get<Succ>(_self->v());
            _stack.emplace_back(_after_expr_rect{e0});
            _stack.emplace_back(_call{e0.get()});
          } else if (std::holds_alternative<Add>(_self->v())) {
            const auto &[e0, e1] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_expr_rect{e0, e1.get()});
            _stack.emplace_back(_call{e0.get()});
          } else if (std::holds_alternative<Mul>(_self->v())) {
            const auto &[e0, e1] = std::get<Mul>(_self->v());
            _stack.emplace_back(_after_first_expr_rect_in_Mul{e0, e1.get()});
            _stack.emplace_back(_call{e0.get()});
          } else {
            const auto &[e0, e1, e2] = std::get<Cond>(_self->v());
            _stack.emplace_back(
                _after_first_expr_rect_in_Cond{e0, e1.get(), e2.get()});
            _stack.emplace_back(_call{e0.get()});
          }
        } else if (std::holds_alternative<_after_expr_rect>(_popped)) {
          auto [e0] = std::move(std::get<_after_expr_rect>(_popped));
          _stack.pop_back();
          _result = succ(*e0, std::move(_result));
        } else if (std::holds_alternative<_after_first_expr_rect>(_popped)) {
          auto [e0, e1_ptr] =
              std::move(std::get<_after_first_expr_rect>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _stack.emplace_back(
              _after_second_expr_rect{std::move(e0), &e1, std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else if (std::holds_alternative<_after_second_expr_rect>(_popped)) {
          const expr &e1 = *std::get<_after_second_expr_rect>(_popped).e1;
          auto [e0, _, expr_rect_result] =
              std::move(std::get<_after_second_expr_rect>(_popped));
          _stack.pop_back();
          _result =
              add(*e0, std::move(expr_rect_result), e1, std::move(_result));
        } else if (std::holds_alternative<_after_first_expr_rect_in_Mul>(
                       _popped)) {
          auto [e0, e1_ptr] =
              std::move(std::get<_after_first_expr_rect_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _stack.emplace_back(
              _after_second_expr_rect_in_Mul{std::move(e0), &e1,
                                             std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else if (std::holds_alternative<_after_second_expr_rect_in_Mul>(
                       _popped)) {
          const expr &e1 =
              *std::get<_after_second_expr_rect_in_Mul>(_popped).e1;
          auto [e0, _, expr_rect_result] =
              std::move(std::get<_after_second_expr_rect_in_Mul>(_popped));
          _stack.pop_back();
          _result =
              mul(*e0, std::move(expr_rect_result), e1, std::move(_result));
        } else if (std::holds_alternative<_after_first_expr_rect_in_Cond>(
                       _popped)) {
          const expr &e2 =
              *std::get<_after_first_expr_rect_in_Cond>(_popped).e2;
          auto [e0, e1_ptr, _] =
              std::move(std::get<_after_first_expr_rect_in_Cond>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _stack.emplace_back(_after_second_expr_rect_in_Cond{
              std::move(e0), &e1, &e2, std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else if (std::holds_alternative<_after_second_expr_rect_in_Cond>(
                       _popped)) {
          const expr &e1 =
              *std::get<_after_second_expr_rect_in_Cond>(_popped).e1;
          auto [e0, _, e2_ptr, expr_rect_result] =
              std::move(std::get<_after_second_expr_rect_in_Cond>(_popped));
          _stack.pop_back();
          const expr &e2 = *e2_ptr;
          _stack.emplace_back(_after_third_expr_rect{
              std::move(e0), &e1, &e2, std::move(expr_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{e2_ptr});
        } else {
          const expr &e1 = *std::get<_after_third_expr_rect>(_popped).e1;
          const expr &e2 = *std::get<_after_third_expr_rect>(_popped).e2;
          auto [e0, _, _, expr_rect_result_0, expr_rect_result_1] =
              std::move(std::get<_after_third_expr_rect>(_popped));
          _stack.pop_back();
          _result = cond(*e0, std::move(expr_rect_result_0), e1,
                         std::move(expr_rect_result_1), e2, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// Alternative expression type for testing different evaluation strategy.
  struct simple_expr {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Plus {
      std::shared_ptr<simple_expr> a0;
      std::shared_ptr<simple_expr> a1;
    };

    struct IfPos {
      std::shared_ptr<simple_expr> a0;
      std::shared_ptr<simple_expr> a1;
      std::shared_ptr<simple_expr> a2;
    };

    using variant_t = std::variant<Lit, Plus, IfPos>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    simple_expr() {}

    explicit simple_expr(Lit _v) : v_(std::move(_v)) {}

    explicit simple_expr(Plus _v) : v_(std::move(_v)) {}

    explicit simple_expr(IfPos _v) : v_(std::move(_v)) {}

    static simple_expr lit(uint64_t a0) { return simple_expr(Lit{a0}); }

    static simple_expr plus(crane::shared_child_slot<simple_expr> a0,
                            crane::shared_child_slot<simple_expr> a1) {
      return simple_expr(Plus{a0.take(), a1.take()});
    }

    static simple_expr ifpos(crane::shared_child_slot<simple_expr> a0,
                             crane::shared_child_slot<simple_expr> a1,
                             crane::shared_child_slot<simple_expr> a2) {
      return simple_expr(IfPos{a0.take(), a1.take(), a2.take()});
    }

    // MANIPULATORS
    ~simple_expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Plus>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<IfPos>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<simple_expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Plus>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<IfPos>(&_v)) {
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

    simple_expr(const simple_expr &) = default;
    simple_expr &operator=(const simple_expr &) = default;
    simple_expr(simple_expr &&) = default;
    simple_expr &operator=(simple_expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `depth_simple e` computes depth of simple expression tree.
    uint64_t depth_simple() const {
      const simple_expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const simple_expr *_self;
      };

      struct _after_first_depth_simple {
        const simple_expr *b;
      };

      struct _after_second_depth_simple {
        uint64_t depth_simple_result;
      };

      struct _after_first_depth_simple_in_IfPos {
        const simple_expr *t;
        const simple_expr *e_;
      };

      struct _after_second_depth_simple_in_IfPos {
        const simple_expr *e_;
        uint64_t depth_simple_result;
      };

      struct _after_third_depth_simple {
        uint64_t depth_simple_result_0;
        uint64_t depth_simple_result_1;
      };

      using _frame = std::variant<
          _call, _after_first_depth_simple, _after_second_depth_simple,
          _after_first_depth_simple_in_IfPos,
          _after_second_depth_simple_in_IfPos, _after_third_depth_simple>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Lit>(_self->v())) {
            _result = 0;
          } else if (std::holds_alternative<Plus>(_self->v())) {
            const auto &[a, b] = std::get<Plus>(_self->v());
            _stack.emplace_back(_after_first_depth_simple{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[c, t, e_] = std::get<IfPos>(_self->v());
            _stack.emplace_back(
                _after_first_depth_simple_in_IfPos{t.get(), e_.get()});
            _stack.emplace_back(_call{c.get()});
          }
        } else if (std::holds_alternative<_after_first_depth_simple>(_popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_depth_simple>(_popped));
          _stack.pop_back();
          const simple_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_depth_simple{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_depth_simple>(_popped)) {
          auto [depth_simple_result] =
              std::move(std::get<_after_second_depth_simple>(_popped));
          _stack.pop_back();
          _result = std::max(depth_simple_result, _result) + 1;
        } else if (std::holds_alternative<_after_first_depth_simple_in_IfPos>(
                       _popped)) {
          const simple_expr &e_ =
              *std::get<_after_first_depth_simple_in_IfPos>(_popped).e_;
          auto [t_ptr, _] =
              std::move(std::get<_after_first_depth_simple_in_IfPos>(_popped));
          _stack.pop_back();
          const simple_expr &t = *t_ptr;
          _stack.emplace_back(_after_second_depth_simple_in_IfPos{&e_,
                                                                  _result});
          _stack.emplace_back(_call{t_ptr});
        } else if (std::holds_alternative<_after_second_depth_simple_in_IfPos>(
                       _popped)) {
          auto [e_ptr_, depth_simple_result] =
              std::move(std::get<_after_second_depth_simple_in_IfPos>(_popped));
          _stack.pop_back();
          const simple_expr &e_ = *e_ptr_;
          _stack.emplace_back(
              _after_third_depth_simple{depth_simple_result, _result});
          _stack.emplace_back(_call{e_ptr_});
        } else {
          auto [depth_simple_result_0, depth_simple_result_1] =
              std::move(std::get<_after_third_depth_simple>(_popped));
          _stack.pop_back();
          _result = std::max(depth_simple_result_0,
                             std::max(depth_simple_result_1, _result)) +
                    1;
        }
      }
      return _result;
    }

    /// `eval_simple e` evaluates simple expression with positive test.
    uint64_t eval_simple() const {
      const simple_expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const simple_expr *_self;
      };

      struct _after_first_eval_simple {
        const simple_expr *b;
      };

      struct _after_second_eval_simple {
        uint64_t eval_simple_result;
      };

      struct _after_first_eval_simple_in_IfPos {
        const simple_expr *then_;
        const simple_expr *else_;
      };

      using _frame = std::variant<_call, _after_first_eval_simple,
                                  _after_second_eval_simple,
                                  _after_first_eval_simple_in_IfPos>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Lit>(_self->v())) {
            const auto &[n] = std::get<Lit>(_self->v());
            _result = std::move(n);
          } else if (std::holds_alternative<Plus>(_self->v())) {
            const auto &[a, b] = std::get<Plus>(_self->v());
            _stack.emplace_back(_after_first_eval_simple{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[cond, then_, else_] = std::get<IfPos>(_self->v());
            _stack.emplace_back(
                _after_first_eval_simple_in_IfPos{then_.get(), else_.get()});
            _stack.emplace_back(_call{cond.get()});
          }
        } else if (std::holds_alternative<_after_first_eval_simple>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval_simple>(_popped));
          _stack.pop_back();
          const simple_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_simple{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_simple>(_popped)) {
          auto [eval_simple_result] =
              std::move(std::get<_after_second_eval_simple>(_popped));
          _stack.pop_back();
          _result = eval_simple_result + _result;
        } else {
          auto [then_ptr_, else_ptr_] =
              std::move(std::get<_after_first_eval_simple_in_IfPos>(_popped));
          _stack.pop_back();
          const simple_expr &then_ = *then_ptr_;
          const simple_expr &else_ = *else_ptr_;
          if (0 < _result) {
            _stack.emplace_back(_call{then_ptr_});
          } else {
            _stack.emplace_back(_call{else_ptr_});
          }
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G, typename H>
    P simple_expr_rec(F &&lit, G &&plus, H &&ifPos) const {
      return this->template simple_expr_rect<P>(lit, plus, ifPos);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P simple_expr_rect(F &&lit, G &&plus, H &&ifPos) const {
      const simple_expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const simple_expr *_self;
      };

      struct _after_first_simple_expr_rect {
        std::shared_ptr<simple_expr> s0;
        const simple_expr *s1;
      };

      struct _after_second_simple_expr_rect {
        std::shared_ptr<simple_expr> s0;
        const simple_expr *s1;
        P simple_expr_rect_result;
      };

      struct _after_first_simple_expr_rect_in_IfPos {
        std::shared_ptr<simple_expr> s0;
        const simple_expr *s1;
        const simple_expr *s2;
      };

      struct _after_second_simple_expr_rect_in_IfPos {
        std::shared_ptr<simple_expr> s0;
        const simple_expr *s1;
        const simple_expr *s2;
        P simple_expr_rect_result;
      };

      struct _after_third_simple_expr_rect {
        std::shared_ptr<simple_expr> s0;
        const simple_expr *s1;
        const simple_expr *s2;
        P simple_expr_rect_result_0;
        P simple_expr_rect_result_1;
      };

      using _frame = std::variant<_call, _after_first_simple_expr_rect,
                                  _after_second_simple_expr_rect,
                                  _after_first_simple_expr_rect_in_IfPos,
                                  _after_second_simple_expr_rect_in_IfPos,
                                  _after_third_simple_expr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Lit>(_self->v())) {
            const auto &[n] = std::get<Lit>(_self->v());
            _result = lit(n);
          } else if (std::holds_alternative<Plus>(_self->v())) {
            const auto &[s0, s1] = std::get<Plus>(_self->v());
            _stack.emplace_back(_after_first_simple_expr_rect{s0, s1.get()});
            _stack.emplace_back(_call{s0.get()});
          } else {
            const auto &[s0, s1, s2] = std::get<IfPos>(_self->v());
            _stack.emplace_back(
                _after_first_simple_expr_rect_in_IfPos{s0, s1.get(), s2.get()});
            _stack.emplace_back(_call{s0.get()});
          }
        } else if (
                std::holds_alternative<_after_first_simple_expr_rect>(_popped)) {
          auto [s0, s1_ptr] =
              std::move(std::get<_after_first_simple_expr_rect>(_popped));
          _stack.pop_back();
          const simple_expr &s1 = *s1_ptr;
          _stack.emplace_back(
              _after_second_simple_expr_rect{std::move(s0), &s1,
                                             std::move(_result)});
          _stack.emplace_back(_call{s1_ptr});
        } else if (
                std::holds_alternative<_after_second_simple_expr_rect>(_popped)) {
          const simple_expr &s1 =
              *std::get<_after_second_simple_expr_rect>(_popped).s1;
          auto [s0, _, simple_expr_rect_result] =
              std::move(std::get<_after_second_simple_expr_rect>(_popped));
          _stack.pop_back();
          _result = plus(*s0, std::move(simple_expr_rect_result), s1,
                         std::move(_result));
        } else if (
                std::holds_alternative<_after_first_simple_expr_rect_in_IfPos>(
                    _popped)) {
          const simple_expr &s2 =
              *std::get<_after_first_simple_expr_rect_in_IfPos>(_popped).s2;
          auto [s0, s1_ptr, _] = std::move(
              std::get<_after_first_simple_expr_rect_in_IfPos>(_popped));
          _stack.pop_back();
          const simple_expr &s1 = *s1_ptr;
          _stack.emplace_back(_after_second_simple_expr_rect_in_IfPos{
              std::move(s0), &s1, &s2, std::move(_result)});
          _stack.emplace_back(_call{s1_ptr});
        } else if (
                std::holds_alternative<_after_second_simple_expr_rect_in_IfPos>(
                    _popped)) {
          const simple_expr &s1 =
              *std::get<_after_second_simple_expr_rect_in_IfPos>(_popped).s1;
          auto [s0, _, s2_ptr, simple_expr_rect_result] = std::move(
              std::get<_after_second_simple_expr_rect_in_IfPos>(_popped));
          _stack.pop_back();
          const simple_expr &s2 = *s2_ptr;
          _stack.emplace_back(_after_third_simple_expr_rect{
              std::move(s0), &s1, &s2, std::move(simple_expr_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{s2_ptr});
        } else {
          const simple_expr &s1 =
              *std::get<_after_third_simple_expr_rect>(_popped).s1;
          const simple_expr &s2 =
              *std::get<_after_third_simple_expr_rect>(_popped).s2;
          auto [s0, _, _, simple_expr_rect_result_0,
                simple_expr_rect_result_1] =
              std::move(std::get<_after_third_simple_expr_rect>(_popped));
          _stack.pop_back();
          _result = ifPos(*s0, std::move(simple_expr_rect_result_0), s1,
                          std::move(simple_expr_rect_result_1), s2,
                          std::move(_result));
        }
      }
      return _result;
    }
  };

  /// Shape type demonstrating or-pattern matching.
  struct shape {
    // TYPES
    struct Circle {
      uint64_t a0;
    };

    struct Square {
      uint64_t a0;
    };

    struct Triangle {
      uint64_t a0;
    };

    using variant_t = std::variant<Circle, Square, Triangle>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Square _v) : v_(std::move(_v)) {}

    explicit shape(Triangle _v) : v_(std::move(_v)) {}

    static shape circle(uint64_t a0) { return shape(Circle{a0}); }

    static shape square(uint64_t a0) { return shape(Square{a0}); }

    static shape triangle(uint64_t a0) { return shape(Triangle{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F, typename G, typename H>
    P shape_rec(F &&circle, G &&square, H &&triangle) const {
      return this->template shape_rect<P>(circle, square, triangle);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &> &&
               std::is_invocable_r_v<P, H &, const uint64_t &>
    P shape_rect(F &&circle, G &&square, H &&triangle) const {
      if (std::holds_alternative<Circle>(this->v())) {
        const auto &[n] = std::get<Circle>(this->v());
        return circle(n);
      } else if (std::holds_alternative<Square>(this->v())) {
        const auto &[n] = std::get<Square>(this->v());
        return square(n);
      } else {
        const auto &[n] = std::get<Triangle>(this->v());
        return triangle(n);
      }
    }
  };

  /// `sum_shapes l` sums values from shapes using unified pattern. Tests
  /// or-pattern style matching in Coq.
  static uint64_t sum_shapes(const List<shape> &l);
  /// `count_by_shape l` counts shapes: (circles, squares, triangles).
  static std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
  count_by_shape(const List<shape> &l);

  /// Alternative expression type with conditionals for testing different
  /// evaluation patterns.
  struct cond_expr {
    // TYPES
    struct CLit {
      uint64_t a0;
    };

    struct CPlus {
      std::shared_ptr<cond_expr> a0;
      std::shared_ptr<cond_expr> a1;
    };

    struct CCond {
      std::shared_ptr<cond_expr> a0;
      std::shared_ptr<cond_expr> a1;
      std::shared_ptr<cond_expr> a2;
    };

    using variant_t = std::variant<CLit, CPlus, CCond>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    cond_expr() {}

    explicit cond_expr(CLit _v) : v_(std::move(_v)) {}

    explicit cond_expr(CPlus _v) : v_(std::move(_v)) {}

    explicit cond_expr(CCond _v) : v_(std::move(_v)) {}

    static cond_expr clit(uint64_t a0) { return cond_expr(CLit{a0}); }

    static cond_expr cplus(crane::shared_child_slot<cond_expr> a0,
                           crane::shared_child_slot<cond_expr> a1) {
      return cond_expr(CPlus{a0.take(), a1.take()});
    }

    static cond_expr ccond(crane::shared_child_slot<cond_expr> a0,
                           crane::shared_child_slot<cond_expr> a1,
                           crane::shared_child_slot<cond_expr> a2) {
      return cond_expr(CCond{a0.take(), a1.take(), a2.take()});
    }

    // MANIPULATORS
    ~cond_expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<CLit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<CPlus>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<CCond>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<cond_expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<CPlus>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<CCond>(&_v)) {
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

    cond_expr(const cond_expr &) = default;
    cond_expr &operator=(const cond_expr &) = default;
    cond_expr(cond_expr &&) = default;
    cond_expr &operator=(cond_expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `depth_cond e` computes depth of conditional expression tree.
    uint64_t depth_cond() const {
      const cond_expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const cond_expr *_self;
      };

      struct _after_first_depth_cond {
        const cond_expr *b;
      };

      struct _after_second_depth_cond {
        uint64_t depth_cond_result;
      };

      struct _after_first_depth_cond_in_CCond {
        const cond_expr *t;
        const cond_expr *e_;
      };

      struct _after_second_depth_cond_in_CCond {
        const cond_expr *e_;
        uint64_t depth_cond_result;
      };

      struct _after_third_depth_cond {
        uint64_t depth_cond_result_0;
        uint64_t depth_cond_result_1;
      };

      using _frame = std::variant<
          _call, _after_first_depth_cond, _after_second_depth_cond,
          _after_first_depth_cond_in_CCond, _after_second_depth_cond_in_CCond,
          _after_third_depth_cond>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<CLit>(_self->v())) {
            _result = 0;
          } else if (std::holds_alternative<CPlus>(_self->v())) {
            const auto &[a, b] = std::get<CPlus>(_self->v());
            _stack.emplace_back(_after_first_depth_cond{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[c, t, e_] = std::get<CCond>(_self->v());
            _stack.emplace_back(
                _after_first_depth_cond_in_CCond{t.get(), e_.get()});
            _stack.emplace_back(_call{c.get()});
          }
        } else if (std::holds_alternative<_after_first_depth_cond>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_depth_cond>(_popped));
          _stack.pop_back();
          const cond_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_depth_cond{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_depth_cond>(_popped)) {
          auto [depth_cond_result] =
              std::move(std::get<_after_second_depth_cond>(_popped));
          _stack.pop_back();
          _result = std::max(depth_cond_result, _result) + 1;
        } else if (std::holds_alternative<_after_first_depth_cond_in_CCond>(
                       _popped)) {
          const cond_expr &e_ =
              *std::get<_after_first_depth_cond_in_CCond>(_popped).e_;
          auto [t_ptr, _] =
              std::move(std::get<_after_first_depth_cond_in_CCond>(_popped));
          _stack.pop_back();
          const cond_expr &t = *t_ptr;
          _stack.emplace_back(_after_second_depth_cond_in_CCond{&e_, _result});
          _stack.emplace_back(_call{t_ptr});
        } else if (std::holds_alternative<_after_second_depth_cond_in_CCond>(
                       _popped)) {
          auto [e_ptr_, depth_cond_result] =
              std::move(std::get<_after_second_depth_cond_in_CCond>(_popped));
          _stack.pop_back();
          const cond_expr &e_ = *e_ptr_;
          _stack.emplace_back(
              _after_third_depth_cond{depth_cond_result, _result});
          _stack.emplace_back(_call{e_ptr_});
        } else {
          auto [depth_cond_result_0, depth_cond_result_1] =
              std::move(std::get<_after_third_depth_cond>(_popped));
          _stack.pop_back();
          _result = std::max(depth_cond_result_0,
                             std::max(depth_cond_result_1, _result)) +
                    1;
        }
      }
      return _result;
    }

    /// `eval_cond e` evaluates conditional expression.
    uint64_t eval_cond() const {
      const cond_expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const cond_expr *_self;
      };

      struct _after_first_eval_cond {
        const cond_expr *b;
      };

      struct _after_second_eval_cond {
        uint64_t eval_cond_result;
      };

      struct _after_first_eval_cond_in_CCond {
        const cond_expr *then_;
        const cond_expr *else_;
      };

      using _frame =
          std::variant<_call, _after_first_eval_cond, _after_second_eval_cond,
                       _after_first_eval_cond_in_CCond>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<CLit>(_self->v())) {
            const auto &[n] = std::get<CLit>(_self->v());
            _result = std::move(n);
          } else if (std::holds_alternative<CPlus>(_self->v())) {
            const auto &[a, b] = std::get<CPlus>(_self->v());
            _stack.emplace_back(_after_first_eval_cond{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[cond, then_, else_] = std::get<CCond>(_self->v());
            _stack.emplace_back(
                _after_first_eval_cond_in_CCond{then_.get(), else_.get()});
            _stack.emplace_back(_call{cond.get()});
          }
        } else if (std::holds_alternative<_after_first_eval_cond>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval_cond>(_popped));
          _stack.pop_back();
          const cond_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_cond{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_cond>(_popped)) {
          auto [eval_cond_result] =
              std::move(std::get<_after_second_eval_cond>(_popped));
          _stack.pop_back();
          _result = eval_cond_result + _result;
        } else {
          auto [then_ptr_, else_ptr_] =
              std::move(std::get<_after_first_eval_cond_in_CCond>(_popped));
          _stack.pop_back();
          const cond_expr &then_ = *then_ptr_;
          const cond_expr &else_ = *else_ptr_;
          if (0 < _result) {
            _stack.emplace_back(_call{then_ptr_});
          } else {
            _stack.emplace_back(_call{else_ptr_});
          }
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G, typename H>
    P cond_expr_rec(F &&cLit, G &&cPlus, H &&cCond) const {
      return this->template cond_expr_rect<P>(cLit, cPlus, cCond);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P cond_expr_rect(F &&cLit, G &&cPlus, H &&cCond) const {
      const cond_expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const cond_expr *_self;
      };

      struct _after_first_cond_expr_rect {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
      };

      struct _after_second_cond_expr_rect {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        P cond_expr_rect_result;
      };

      struct _after_first_cond_expr_rect_in_CCond {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        const cond_expr *c2;
      };

      struct _after_second_cond_expr_rect_in_CCond {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        const cond_expr *c2;
        P cond_expr_rect_result;
      };

      struct _after_third_cond_expr_rect {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        const cond_expr *c2;
        P cond_expr_rect_result_0;
        P cond_expr_rect_result_1;
      };

      using _frame = std::variant<
          _call, _after_first_cond_expr_rect, _after_second_cond_expr_rect,
          _after_first_cond_expr_rect_in_CCond,
          _after_second_cond_expr_rect_in_CCond, _after_third_cond_expr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<CLit>(_self->v())) {
            const auto &[n] = std::get<CLit>(_self->v());
            _result = cLit(n);
          } else if (std::holds_alternative<CPlus>(_self->v())) {
            const auto &[c0, c1] = std::get<CPlus>(_self->v());
            _stack.emplace_back(_after_first_cond_expr_rect{c0, c1.get()});
            _stack.emplace_back(_call{c0.get()});
          } else {
            const auto &[c0, c1, c2] = std::get<CCond>(_self->v());
            _stack.emplace_back(
                _after_first_cond_expr_rect_in_CCond{c0, c1.get(), c2.get()});
            _stack.emplace_back(_call{c0.get()});
          }
        } else if (std::holds_alternative<_after_first_cond_expr_rect>(_popped)) {
          auto [c0, c1_ptr] =
              std::move(std::get<_after_first_cond_expr_rect>(_popped));
          _stack.pop_back();
          const cond_expr &c1 = *c1_ptr;
          _stack.emplace_back(_after_second_cond_expr_rect{std::move(c0), &c1,
                                                           std::move(_result)});
          _stack.emplace_back(_call{c1_ptr});
        } else if (
                std::holds_alternative<_after_second_cond_expr_rect>(_popped)) {
          const cond_expr &c1 =
              *std::get<_after_second_cond_expr_rect>(_popped).c1;
          auto [c0, _, cond_expr_rect_result] =
              std::move(std::get<_after_second_cond_expr_rect>(_popped));
          _stack.pop_back();
          _result = cPlus(*c0, std::move(cond_expr_rect_result), c1,
                          std::move(_result));
        } else if (std::holds_alternative<_after_first_cond_expr_rect_in_CCond>(
                       _popped)) {
          const cond_expr &c2 =
              *std::get<_after_first_cond_expr_rect_in_CCond>(_popped).c2;
          auto [c0, c1_ptr, _] = std::move(
              std::get<_after_first_cond_expr_rect_in_CCond>(_popped));
          _stack.pop_back();
          const cond_expr &c1 = *c1_ptr;
          _stack.emplace_back(_after_second_cond_expr_rect_in_CCond{
              std::move(c0), &c1, &c2, std::move(_result)});
          _stack.emplace_back(_call{c1_ptr});
        } else if (
                std::holds_alternative<_after_second_cond_expr_rect_in_CCond>(
                    _popped)) {
          const cond_expr &c1 =
              *std::get<_after_second_cond_expr_rect_in_CCond>(_popped).c1;
          auto [c0, _, c2_ptr, cond_expr_rect_result] = std::move(
              std::get<_after_second_cond_expr_rect_in_CCond>(_popped));
          _stack.pop_back();
          const cond_expr &c2 = *c2_ptr;
          _stack.emplace_back(_after_third_cond_expr_rect{
              std::move(c0), &c1, &c2, std::move(cond_expr_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{c2_ptr});
        } else {
          const cond_expr &c1 =
              *std::get<_after_third_cond_expr_rect>(_popped).c1;
          const cond_expr &c2 =
              *std::get<_after_third_cond_expr_rect>(_popped).c2;
          auto [c0, _, _, cond_expr_rect_result_0, cond_expr_rect_result_1] =
              std::move(std::get<_after_third_cond_expr_rect>(_popped));
          _stack.pop_back();
          _result =
              cCond(*c0, std::move(cond_expr_rect_result_0), c1,
                    std::move(cond_expr_rect_result_1), c2, std::move(_result));
        }
      }
      return _result;
    }
  };
};
