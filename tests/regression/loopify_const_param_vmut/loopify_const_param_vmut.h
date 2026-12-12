#pragma once
/// @file
/// Under `Set Crane Loopify`, `refs` calls its local fixpoint `all` from two
/// match branches, once in tail position (`Fn`) and once after a direct call to
/// `refs` (`Inn`); `all` calls back into `refs`. The machine adopts `all` as a
/// second entry, so Normalize must bind the non-tail call to `all` in the let's
/// body like a call to `refs`: otherwise it stays inside the expression after
/// the first call, no frame resumes after it, and the machine is declined, its
/// fallback reading the const reference parameter through `v_mut()` and moving
/// out of it. Expected: compiles; `refs t` is `"a"; "b"; "c"`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct LoopifyConstParamVmut {
  struct expr {
    // TYPES
    struct Col {
      std::string a0;
    };

    struct Lit {};

    struct Fn {
      uint64_t a0;
      std::shared_ptr<List<expr>> a1;
    };

    struct Inn {
      std::shared_ptr<expr> a0;
      std::shared_ptr<List<expr>> a1;
    };

    using variant_t = std::variant<Col, Lit, Fn, Inn>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Col _v) : v_(std::move(_v)) {}

    explicit expr(Lit _v) : v_(_v) {}

    explicit expr(Fn _v) : v_(std::move(_v)) {}

    explicit expr(Inn _v) : v_(std::move(_v)) {}

    static expr col(std::string a0) { return expr(Col{std::move(a0)}); }

    static expr lit() { return expr(Lit{}); }

    static expr fn(uint64_t a0, List<expr> a1) {
      return expr(Fn{a0, std::make_shared<List<expr>>(std::move(a1))});
    }

    static expr inn(crane::shared_child_slot<expr> a0, List<expr> a1) {
      return expr(Inn{a0.take(), std::make_shared<List<expr>>(std::move(a1))});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Col>(v_mut())) {
        return;
      }
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Fn>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<expr>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<expr>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<expr>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a1.reset();
          }
        }
        if (auto *_alt = std::get_if<Inn>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<expr>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<expr>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<expr>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a1.reset();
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

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const std::string &>
  static P expr_rect(F &&col, P lit, G &&fn, H &&inn, const expr &e) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const expr *e;
    };

    struct _after_expr_rect {
      std::shared_ptr<expr> e0;
      std::shared_ptr<List<expr>> l;
    };

    using _frame = std::variant<_call, _after_expr_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const expr &e = *std::get<_call>(_popped).e;
        _stack.pop_back();
        if (std::holds_alternative<expr::Col>(e.v())) {
          const auto &[s] = std::get<expr::Col>(e.v());
          _result = col(s);
        } else if (std::holds_alternative<expr::Lit>(e.v())) {
          _result = lit;
        } else if (std::holds_alternative<expr::Fn>(e.v())) {
          const auto &[n, l] = std::get<expr::Fn>(e.v());
          _result = fn(n, *l);
        } else {
          const auto &[e0, l] = std::get<expr::Inn>(e.v());
          _stack.emplace_back(_after_expr_rect{e0, l});
          _stack.emplace_back(_call{e0.get()});
        }
      } else {
        auto [e0, l] = std::move(std::get<_after_expr_rect>(_popped));
        _stack.pop_back();
        _result = inn(*e0, std::move(_result), *l);
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H>
  static P expr_rec(F &&col, P lit, G &&fn, H &&inn, const expr &e) {
    return expr_rect<P>(col, std::move(lit), fn, inn, e);
  }

  static List<std::string> refs(const expr &e);
  static inline const expr t = expr::inn(
      expr::col("a"),
      List<expr>::cons(
          expr::fn(0, List<expr>::cons(
                          expr::col("b"),
                          List<expr>::cons(expr::lit(), List<expr>::nil()))),
          List<expr>::cons(expr::col("c"), List<expr>::nil())));
};
