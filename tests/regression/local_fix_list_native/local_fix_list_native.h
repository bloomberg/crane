#pragma once
/// @file
/// Crane bug (fixed), native stack: under `Set Crane Loopify` a local fixpoint
/// over a list whose steps are sequenced by a `bind` stayed native recursion,
/// and the stack grew with the list: `local n` crashed (segmentation fault, 8
/// MB stack) at n = 5742 at -O0 and n = 7468 at -O2. Two causes. The binds of a
/// loopified function are unfolded where that takes a recursive call out of a
/// continuation, but the calls a local fixpoint makes of itself did not count
/// as such, so `pairs` called itself inside the closure given to `bind`. And
/// `walk` is a method, in whose body only local tail loops were lowered, no
/// local machine. `top` is the same recursion with the list walked by a
/// top-level fixpoint `tpairs`, and `flat` a local fixpoint in a function that
/// does not recurse. Expected: each runs on an explicit stack; `local`, `top`
/// and `flat` of 100000 are 100000.
///
/// qedb: `Typed/Resolve.v` `regroup` (`all`, `pairs`; about 20 KB a WHEN, 410
/// crash).

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct LocalFixListNative {
  template <typename A> struct res {
    // TYPES
    struct Ok {
      A a;
    };

    struct Err {
      uint64_t n;
    };

    using variant_t = std::variant<Ok, Err>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    res() {}

    explicit res(Ok _v) : v_(std::move(_v)) {}

    explicit res(Err _v) : v_(std::move(_v)) {}

    static res<A> ok(A a) { return res<A>(Ok{std::move(a)}); }

    static res<A> err(uint64_t n) { return res<A>(Err{n}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<res<T1>, F &, const A &>
    res<T1> bind(F &&f) const {
      if (std::holds_alternative<Ok>(this->v())) {
        const auto &[a] = std::get<Ok>(this->v());
        return f(a);
      } else {
        const auto &[n] = std::get<Err>(this->v());
        return res<T1>::err(n);
      }
    }

    template <typename T1, typename F, typename G>
    T1 res_rec(F &&ok, G &&err) const {
      return this->template res_rect<T1>(ok, err);
    }

    template <typename T1, typename F, typename G>
      requires std::is_invocable_r_v<T1, F &, const A &> &&
               std::is_invocable_r_v<T1, G &, const uint64_t &>
    T1 res_rect(F &&ok, G &&err) const {
      if (std::holds_alternative<Ok>(this->v())) {
        const auto &[a] = std::get<Ok>(this->v());
        return ok(a);
      } else {
        const auto &[n] = std::get<Err>(this->v());
        return err(n);
      }
    }
  };

  struct expr {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Neg {
      std::shared_ptr<expr> a0;
    };

    struct Case {
      std::shared_ptr<List<std::pair<expr, expr>>> a0;
    };

    using variant_t = std::variant<Lit, Neg, Case>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Neg _v) : v_(std::move(_v)) {}

    explicit expr(Case _v) : v_(std::move(_v)) {}

    static expr lit(uint64_t a0) { return expr(Lit{a0}); }

    static expr neg(crane::shared_child_slot<expr> a0) {
      return expr(Neg{a0.take()});
    }

    static expr Case_(List<std::pair<expr, expr>> a0) {
      return expr(
          Case{std::make_shared<List<std::pair<expr, expr>>>(std::move(a0))});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Neg>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Neg>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
        if (auto *_alt = std::get_if<Case>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            crane::small_vector<std::shared_ptr<List<std::pair<expr,
                                                               expr>>>> _hw1;
            if (auto *_ha5 = std::get_if<List<std::pair<expr, expr>>::Cons>(
                    &_alt->a0->v_mut())) {
              _stack.push_back(std::make_shared<expr>(std::move(_ha5->a.first)));
              _stack.push_back(
                  std::make_shared<expr>(std::move(_ha5->a.second)));
              _hw1.push_back(std::move(_ha5->l));
            }
            while (!_hw1.empty()) {
              auto _hw1p = std::move(_hw1.back());
              _hw1.pop_back();
              if (!_hw1p || _hw1p.use_count() != 1) {
                continue;
              }
              std::atomic_thread_fence(std::memory_order_acquire);
              auto &_hw1e = *_hw1p;
              if (auto *_ha3 = std::get_if<List<std::pair<expr, expr>>::Cons>(
                      &_hw1e.v_mut())) {
                _stack.push_back(
                    std::make_shared<expr>(std::move(_ha3->a.first)));
                _stack.push_back(
                    std::make_shared<expr>(std::move(_ha3->a.second)));
                _hw1.push_back(std::move(_ha3->l));
              }
            }
            _alt->a0.reset();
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

    res<std::pair<expr, List<uint64_t>>> twalk(const List<uint64_t> &cs) const {
      std::size_t _pending = 0;
      const expr *cur = this;
      while (true) {
        if (std::holds_alternative<Lit>(cur->v())) {
          const auto &[n] = std::get<Lit>(cur->v());
          res<std::pair<expr, List<uint64_t>>> _result =
              res<std::pair<expr, List<uint64_t>>>::ok(
                  std::make_pair(expr::lit(n + 1), cs));
          while (_pending != 0) {
            _result = _result.template bind<std::pair<expr, List<uint64_t>>>(
                [](std::pair<expr, List<uint64_t>> pat) {
                  auto [a1, cs1] = std::move(pat);
                  return res<std::pair<expr, List<uint64_t>>>::ok(
                      std::make_pair(expr::neg(std::move(a1)), std::move(cs1)));
                });
            --_pending;
          }
          return _result;
        } else if (std::holds_alternative<Neg>(cur->v())) {
          const auto &[a] = std::get<Neg>(cur->v());
          ++_pending;
          cur = a.get();
        } else {
          const auto &[ws] = std::get<Case>(cur->v());
          res<std::pair<expr, List<uint64_t>>> _result =
              tpairs(
                  [](const List<uint64_t> &_x0, const expr &_x1) {
                    return _x1.twalk(_x0);
                  },
                  cs,
                  *ws)
                  .template bind<std::pair<expr, List<uint64_t>>>([](std::pair<
                      List<std::pair<expr, expr>>, List<uint64_t>> pat) {
                    auto [ws1, cs1] = std::move(pat);
                    return res<std::pair<expr, List<uint64_t>>>::ok(
                        std::make_pair(expr::Case_(std::move(ws1)),
                                       std::move(cs1)));
                  });
          while (_pending != 0) {
            _result = _result.template bind<std::pair<expr, List<uint64_t>>>(
                [](std::pair<expr, List<uint64_t>> pat) {
                  auto [a1, cs1] = std::move(pat);
                  return res<std::pair<expr, List<uint64_t>>>::ok(
                      std::make_pair(expr::neg(std::move(a1)), std::move(cs1)));
                });
            --_pending;
          }
          return _result;
        }
      }
    }

    res<std::pair<expr, List<uint64_t>>> walk(const List<uint64_t> &cs) const {
      std::size_t _pending = 0;
      const expr *cur = this;
      while (true) {
        auto pairs = [&](const List<uint64_t> &cs0,
                         const List<std::pair<expr,
                                              expr>> &ws)
            -> res<std::pair<List<std::pair<expr, expr>>, List<uint64_t>>> {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            const List<std::pair<expr, expr>> *ws;
            List<uint64_t> cs0;
          };

          struct _after_pairs {
            expr w1;
            expr r1;
          };

          using _frame = std::variant<_call, _after_pairs>;
          res<std::pair<List<std::pair<expr, expr>>, List<uint64_t>>> _result{};
          crane::nested_stack<_frame> _stack;
          _stack.emplace_back(_call{&ws, cs0});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              const List<std::pair<expr, expr>> &ws =
                  *std::get<_call>(_popped).ws;
              auto [_, cs0] = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              if (std::holds_alternative<List<std::pair<expr, expr>>::Nil>(
                      ws.v())) {
                _result = res<
                    std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>::ok(
                    std::make_pair(List<std::pair<expr, expr>>::nil(), cs0));
              } else {
                const auto &[p, tl] =
                    std::get<List<std::pair<expr, expr>>::Cons>(ws.v());
                const auto &[w, r] = p;
                res<std::pair<expr, List<uint64_t>>> _tmp3 = w.walk(cs0);
                if (std::holds_alternative<
                        res<std::pair<expr, List<uint64_t>>>::Ok>(_tmp3.v_mut())) {
                  auto &[a] =
                      std::get<res<std::pair<expr, List<uint64_t>>>::Ok>(
                          _tmp3.v_mut());
                  auto [w1, cs1] = std::move(a);
                  res<std::pair<expr, List<uint64_t>>> _tmp2 =
                      r.walk(std::move(cs1));
                  if (std::holds_alternative<
                          res<std::pair<expr, List<uint64_t>>>::Ok>(
                          _tmp2.v_mut())) {
                    auto &[a0] =
                        std::get<res<std::pair<expr, List<uint64_t>>>::Ok>(
                            _tmp2.v_mut());
                    auto [r1, cs2] = std::move(a0);
                    _stack.emplace_back(
                        _after_pairs{std::move(w1), std::move(r1)});
                    _stack.emplace_back(_call{tl.get(), std::move(cs2)});
                  } else {
                    auto &[n] =
                        std::get<res<std::pair<expr, List<uint64_t>>>::Err>(
                            _tmp2.v_mut());
                    _result =
                        res<std::pair<List<std::pair<expr, expr>>,
                                      List<uint64_t>>>::err(std::move(n));
                  }
                } else {
                  auto &[n] =
                      std::get<res<std::pair<expr, List<uint64_t>>>::Err>(
                          _tmp3.v_mut());
                  _result =
                      res<std::pair<List<std::pair<expr, expr>>,
                                    List<uint64_t>>>::err(std::move(n));
                }
              }
            } else {
              auto [w1, r1] = std::move(std::get<_after_pairs>(_popped));
              _stack.pop_back();
              _result = _result.template bind<
                  std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>([
                  =, r1 = std::move(r1), w1 = std::move(w1)](
                  std::pair<List<std::pair<expr, expr>>, List<uint64_t>> pat) {
                auto [tl1, cs3] = std::move(pat);
                return res<
                    std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>::ok(
                    std::make_pair(
                        List<std::pair<expr, expr>>::cons(
                            std::make_pair(w1, r1), std::move(tl1)),
                        std::move(cs3)));
              });
            }
          }
          return _result;
        };
        if (std::holds_alternative<Lit>(cur->v())) {
          const auto &[n] = std::get<Lit>(cur->v());
          res<std::pair<expr, List<uint64_t>>> _result =
              res<std::pair<expr, List<uint64_t>>>::ok(
                  std::make_pair(expr::lit(n + 1), cs));
          while (_pending != 0) {
            _result = _result.template bind<std::pair<expr, List<uint64_t>>>(
                [](std::pair<expr, List<uint64_t>> pat) {
                  auto [a1, cs1] = std::move(pat);
                  return res<std::pair<expr, List<uint64_t>>>::ok(
                      std::make_pair(expr::neg(std::move(a1)), std::move(cs1)));
                });
            --_pending;
          }
          return _result;
        } else if (std::holds_alternative<Neg>(cur->v())) {
          const auto &[a] = std::get<Neg>(cur->v());
          ++_pending;
          cur = a.get();
        } else {
          const auto &[ws] = std::get<Case>(cur->v());
          res<std::pair<expr, List<uint64_t>>> _result =
              pairs(cs, *ws).template bind<std::pair<expr, List<uint64_t>>>([](
                  std::pair<List<std::pair<expr, expr>>, List<uint64_t>> pat) {
                auto [ws1, cs1] = std::move(pat);
                return res<std::pair<expr, List<uint64_t>>>::ok(
                    std::make_pair(expr::Case_(std::move(ws1)),
                                   std::move(cs1)));
              });
          while (_pending != 0) {
            _result = _result.template bind<std::pair<expr, List<uint64_t>>>(
                [](std::pair<expr, List<uint64_t>> pat) {
                  auto [a1, cs1] = std::move(pat);
                  return res<std::pair<expr, List<uint64_t>>>::ok(
                      std::make_pair(expr::neg(std::move(a1)), std::move(cs1)));
                });
            --_pending;
          }
          return _result;
        }
      }
    }

    template <typename P, typename F, typename G, typename H>
    P expr_rec(F &&lit, G &&neg, H &&case_) const {
      return this->template expr_rect<P>(lit, neg, case_);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P expr_rect(F &&lit, G &&neg, H &&case_) const {
      const expr *_self = this;

      // _stack holds the calls still to run and the work left after each.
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
          if (std::holds_alternative<Lit>(_self->v())) {
            const auto &[n] = std::get<Lit>(_self->v());
            _result = lit(n);
          } else if (std::holds_alternative<Neg>(_self->v())) {
            const auto &[e0] = std::get<Neg>(_self->v());
            _stack.emplace_back(_after_expr_rect{e0});
            _stack.emplace_back(_call{e0.get()});
          } else {
            const auto &[l] = std::get<Case>(_self->v());
            _result = case_(*l);
          }
        } else {
          auto [e0] = std::move(std::get<_after_expr_rect>(_popped));
          _stack.pop_back();
          _result = neg(*e0, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename F>
  static res<std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>
  tpairs(F &&f, const List<uint64_t> &cs0,
         const List<std::pair<expr, expr>> &ws) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<std::pair<expr, expr>> *ws;
      List<uint64_t> cs0;
    };

    struct _after_tpairs {
      expr w1;
      expr r1;
    };

    using _frame = std::variant<_call, _after_tpairs>;
    res<std::pair<List<std::pair<expr, expr>>, List<uint64_t>>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&ws, cs0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<std::pair<expr, expr>> &ws = *std::get<_call>(_popped).ws;
        auto [_, cs0] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<List<std::pair<expr, expr>>::Nil>(ws.v())) {
          _result =
              res<std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>::ok(
                  std::make_pair(List<std::pair<expr, expr>>::nil(),
                                 std::move(cs0)));
        } else {
          const auto &[p, tl] =
              std::get<List<std::pair<expr, expr>>::Cons>(ws.v());
          const auto &[w, r] = p;
          auto &&_sv0 = f(std::move(cs0), w);
          if (std::holds_alternative<res<std::pair<expr, List<uint64_t>>>::Ok>(
                  _sv0.v())) {
            const auto &[a] =
                std::get<res<std::pair<expr, List<uint64_t>>>::Ok>(_sv0.v());
            const auto &[w1, cs1] = a;
            auto &&_sv1 = f(cs1, r);
            if (std::holds_alternative<res<std::pair<expr,
                                                     List<uint64_t>>>::Ok>(
                    _sv1.v())) {
              const auto &[a0] =
                  std::get<res<std::pair<expr, List<uint64_t>>>::Ok>(_sv1.v());
              const auto &[r1, cs2] = a0;
              _stack.emplace_back(_after_tpairs{w1, r1});
              _stack.emplace_back(_call{tl.get(), cs2});
            } else {
              const auto &[n] =
                  std::get<res<std::pair<expr, List<uint64_t>>>::Err>(_sv1.v());
              _result = res<
                  std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>::err(
                  n);
            }
          } else {
            const auto &[n] =
                std::get<res<std::pair<expr, List<uint64_t>>>::Err>(_sv0.v());
            _result = res<
                std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>::err(n);
          }
        }
      } else {
        auto [w1, r1] = std::move(std::get<_after_tpairs>(_popped));
        _stack.pop_back();
        _result = _result.template bind<
            std::pair<List<std::pair<expr, expr>>, List<uint64_t>>>(
            [=, r1 = std::move(r1), w1 = std::move(w1)](
                std::pair<List<std::pair<expr, expr>>, List<uint64_t>> pat) {
              auto [tl1, cs3] = std::move(pat);
              return res<std::pair<List<std::pair<expr, expr>>,
                                   List<uint64_t>>>::ok(std::make_pair(
                  List<std::pair<expr, expr>>::cons(std::make_pair(w1, r1),
                                                    std::move(tl1)),
                  std::move(cs3)));
            });
      }
    }
    return _result;
  }

  static List<std::pair<expr, expr>> arms(uint64_t n,
                                          List<std::pair<expr, expr>> acc);
  static uint64_t count(const res<std::pair<expr, List<uint64_t>>> &r);
  static uint64_t local(uint64_t n);
  static uint64_t top(uint64_t n);
  static res<uint64_t> step(uint64_t x);
  static uint64_t flat(uint64_t n);
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<A>> _root{};
  std::shared_ptr<List<A>> *_write = nullptr;
  while (n != 0) {
    auto _cell = typename List<A>::Cons(x, nullptr);
    List<A> &_node =
        _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
    --n;
  }
  auto _value = List<A>::nil();
  (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
