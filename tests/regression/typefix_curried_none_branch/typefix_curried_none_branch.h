#pragma once
/// @file
/// Regression (from qedb's verified SQL parser): a lambda whose type is a
/// type-level fixpoint (`curried ys R`, `R = option nat`) returns `None` in one
/// match branch and a call returning `option nat` in the other. The lambda's
/// type is a box, which says nothing about what the lambda returns, so its body
/// is built at its own closed codomain: the `None` is
/// `std::optional<uint64_t>()`, matching the other branch. The boxed argument
/// `Some (inr true)`, built at `Sum<List<crane::obj>, crane::obj>` inside a
/// `std::optional<crane::obj>`, is read back at the lambda's concrete parameter
/// type. The branch-result variant of typefix_curried_none_obj. `test` is 1.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  template <typename U0, typename U1>
  Sum(const Sum<U0, U1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<U0, U1>::Inl>(_other.v())) {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const U0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const U1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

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
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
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
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

struct TypefixCurriedNoneBranch {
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

  template <typename R> static R apply2(const List<Sym> &ys, curried<R> r) {
    if (std::holds_alternative<List<Sym>::Nil>(ys.v())) {
      return crane_any_cast<R>(std::move(r));
    }
    const auto &[s, ys_] = std::get<List<Sym>::Cons>(ys.v());
    switch (s) {
    case Sym::A: {
      return apply2<R>(*ys_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                                 std::move(r))(UINT64_C(3)));
    }
    case Sym::B: {
      return apply2<R>(
          *ys_,
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(std::move(r))(
              std::make_optional<crane::obj>(
                  crane::obj(Sum<List<crane::obj>, crane::obj>::inr(true)))));
    }
    default:
      std::unreachable();
    }
  }

  static std::optional<uint64_t> check(bool b, uint64_t n);
  static inline const curried<std::optional<uint64_t>> act = crane_erase_fn(
      [](uint64_t e, const std::optional<Sum<List<uint64_t>, bool>> &r) {
        if (r.has_value()) {
          const Sum<List<uint64_t>, bool> &s = *r;
          if (std::holds_alternative<Sum<List<uint64_t>, bool>::Inl>(s.v())) {
            return std::optional<uint64_t>();
          } else {
            return check(e == 3, 7);
          }
        } else {
          return std::optional<uint64_t>();
        }
      });
  static inline const uint64_t test = []() -> uint64_t {
    auto _cs = apply2<std::optional<uint64_t>>(
        List<Sym>::cons(Sym::A, List<Sym>::cons(Sym::B, List<Sym>::nil())),
        act);
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n;
    } else {
      return 1;
    }
  }();
};
