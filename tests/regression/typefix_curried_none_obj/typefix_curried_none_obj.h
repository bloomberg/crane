#pragma once
/// @file
/// Regression (from qedb's verified SQL parser): a lambda whose type is a
/// type-level fixpoint (`curried ys R`, computed by recursion on `ys`) is built
/// boxed, and it builds `Trim None a`, where `Trim`'s first field is
/// `option expr`. A field the declaration writes at a closed type is built at
/// that type, not at the erased shape the enclosing box asks for, so the `None`
/// is `std::optional<expr>()` and `test` is 10.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <stdexcept>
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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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

struct TypefixCurriedNoneObj {
  struct expr {
    // TYPES
    struct Lit {
      uint64_t n;
    };

    struct Trim {
      std::shared_ptr<std::optional<expr>> c;
      std::shared_ptr<expr> a;
    };

    using variant_t = std::variant<Lit, Trim>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Trim _v) : v_(std::move(_v)) {}

    static expr lit(uint64_t n) { return expr(Lit{n}); }

    static expr trim(std::optional<expr> c, crane::shared_child_slot<expr> a) {
      return expr(
          Trim{std::make_shared<std::optional<expr>>(std::move(c)), a.take()});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Trim>(&_v)) {
          if (_alt->c && _alt->c.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            if (_alt->c->has_value()) {
              _stack.push_back(std::make_shared<expr>(std::move(*(*_alt->c))));
            }
            _alt->c.reset();
          }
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

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P expr_rect(F &&lit, G &&trim, const expr &e) {
    if (std::holds_alternative<expr::Lit>(e.v())) {
      const auto &[n] = std::get<expr::Lit>(e.v());
      return lit(n);
    } else {
      const auto &[c, a] = std::get<expr::Trim>(e.v());
      return trim(*c, *a, expr_rect<P>(lit, trim, *a));
    }
  }

  template <typename P, typename F, typename G>
  static P expr_rec(F &&lit, G &&trim, const expr &e) {
    return expr_rect<P>(lit, trim, e);
  }

  enum class Sym { A, B };

  template <typename P> static P sym_rect(P a, P b, Sym s) {
    switch (s) {
    case Sym::A: {
      return a;
    }
    case Sym::B: {
      return b;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P sym_rec(P a, P b, Sym s) {
    return sym_rect<P>(std::move(a), std::move(b), s);
  }

  using semty = crane::obj;
  template <typename R = void> using curried = crane::obj;
  static expr apply2(const List<Sym> &ys, curried<expr> r);
  static inline const curried<expr> act =
      crane_erase_fn([](uint64_t, const expr &a) {
        return expr::trim(std::optional<expr>(), a);
      });
  static uint64_t size(const expr &e);
  static inline const uint64_t test = size(apply2(
      List<Sym>::cons(Sym::A, List<Sym>::cons(Sym::B, List<Sym>::nil())), act));
};
