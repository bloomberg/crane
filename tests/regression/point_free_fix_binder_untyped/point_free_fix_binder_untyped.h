#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

using base = crane::obj;
/// A monad the recursion below is generic in, so that the recursive function is
/// passed as a {i value} rather than applied.
template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};
/// The class the section is parameterised by. Rocq prepends the section's
/// `Context` to every definition in it, so a use of `freeze` inside the section
/// is already applied to one argument.
template <typename I>
concept Params = requires {
  typename I::base;
} && (requires {
  {
    I::base_default()
  }
  -> std::convertible_to<typename I::base>;
} || requires {
  {
    I::base_default
  }
  -> std::convertible_to<typename I::base>;
});
/// Four more parameters that extraction erases. They are what make the
/// fixpoint's ML signature longer than the arguments it is applied to, which is
/// the condition `general_optimize_fix` fires on.
template <typename I, typename X>
concept C1 = requires {
  { I::c1(std::declval<X>()) } -> std::convertible_to<X>;
};
template <typename I, typename X>
concept C2 = requires {
  { I::c2(std::declval<X>()) } -> std::convertible_to<X>;
};
template <typename I, typename X>
concept C3 = requires {
  { I::c3(std::declval<X>()) } -> std::convertible_to<X>;
};
template <typename I, typename X>
concept C4 = requires {
  { I::c4(std::declval<X>()) } -> std::convertible_to<X>;
};

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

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

template <typename base> struct Tree {
  // TYPES
  struct Leaf {
    base b;
  };

  struct Node {
    std::shared_ptr<List<Tree<base>>> kids;
  };

  using variant_t = std::variant<Leaf, Node>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Tree() {}

  explicit Tree(Leaf _v) : v_(std::move(_v)) {}

  explicit Tree(Node _v) : v_(std::move(_v)) {}

  template <typename U>
    requires crane_convertible<base, const U &>
  Tree(const Tree<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Tree<U>::Leaf>(_other.v())) {
            const auto &[b] = std::get<typename Tree<U>::Leaf>(_other.v());
            return Leaf{[&]() -> base {
              if constexpr (crane_convertible<base, const U &>) {
                return crane_convert<base>(b);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[kids] = std::get<typename Tree<U>::Node>(_other.v());
            return Node{kids ? std::make_shared<List<Tree<base>>>(
                                   crane_convert<List<Tree<base>>>(*kids))
                             : nullptr};
          }
        }()) {}

  static Tree<base> leaf(base b) { return Tree<base>(Leaf{std::move(b)}); }

  static Tree<base> node(List<Tree<base>> kids) {
    return Tree<base>(Node{std::make_shared<List<Tree<base>>>(std::move(kids))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct option_monad {
  template <typename A0> using m = std::optional<A0>;

  template <typename A0> static std::optional<A0> ret(A0 x) {
    return std::make_optional<A0>(std::move(x));
  }

  template <typename A0, typename A1>
  static std::optional<A1> bind(std::optional<A0> o,
                                crane::fn<std::optional<A1>(A0)> f) {
    if (o.has_value()) {
      const A0 &x = *o;
      return f(x);
    }
    return std::optional<A1>();
  }
};

static_assert(Monad<option_monad>);

struct Denote {
  template <Monad MonadI, typename A>
  static typename MonadI::template m<A> ret(const A &x);
  template <Monad MonadI, typename A, typename B, typename F>
  static typename MonadI::template m<B> bind(typename MonadI::template m<A> x,
                                             F &&x0);
  template <Monad MonadI, typename A, typename B>
  static typename MonadI::template m<List<B>> map_monad(
      const std::type_identity_t<crane::fn<typename MonadI::template m<B>(A)>> &f,
      const List<A> &l);
  /// `freeze` refers to itself {i point-free}: `map_monad freeze kids` passes
  /// it as a value, so there is no redex for `normalize` to reduce. The lambdas
  /// `general_optimize_fix` wraps around the recursive occurrence therefore
  /// survive into the C++ backend, and need real types -- they used to be
  /// written `Taxiom`, which prints as the undeclared type `axiom`.
  template <typename C4I, typename C3I, typename C2I, typename C1I,
            Params ParamsI, typename X>
    requires C4<C4I, X> && C3<C3I, X> && C2<C2I, X> && C1<C1I, X>
  static std::optional<Tree<typename ParamsI::base>>
  freeze(const Tree<typename ParamsI::base> &t);
};

struct nat_params {
  using base = Nat;

  static Nat base_default() { return Nat::o(); }
};

static_assert(Params<nat_params>);

struct c1n {
  static Nat c1(Nat x) { return x; }
};

static_assert(C1<c1n, Nat>);

struct c2n {
  static Nat c2(Nat x) { return x; }
};

static_assert(C2<c2n, Nat>);

struct c3n {
  static Nat c3(Nat x) { return x; }
};

static_assert(C3<c3n, Nat>);

struct c4n {
  static Nat c4(Nat x) { return x; }
};

static_assert(C4<c4n, Nat>);
std::optional<Tree<nat_params::base>> go(const Tree<nat_params::base> &t);

template <Monad MonadI, typename A>
typename MonadI::template m<A> Denote::ret(const A &x) {
  return MonadI::template ret<A>(x);
}

template <Monad MonadI, typename A, typename B, typename F>
typename MonadI::template m<B> Denote::bind(typename MonadI::template m<A> x,
                                            F &&x0) {
  return MonadI::template bind<A, B>(std::move(x), x0);
}

template <Monad MonadI, typename A, typename B>
typename MonadI::template m<List<B>> Denote::map_monad(
    const std::type_identity_t<crane::fn<typename MonadI::template m<B>(A)>> &f,
    const List<A> &l) {
  if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
    return MonadI::template ret<List<B>>(List<B>::nil());
  }
  const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
  const List<A> &xs_value = *xs;
  return MonadI::template bind<B, List<B>>(
      f(x), [=, f = f, xs_value = xs_value](const B &y) {
        return MonadI::template bind<List<B>, List<B>>(
            map_monad<MonadI, A, B>(f, xs_value),
            [=, y = y](const List<B> &ys) {
              return MonadI::template ret<List<B>>(List<B>::cons(y, ys));
            });
      });
}

template <typename C4I, typename C3I, typename C2I, typename C1I,
          Params ParamsI, typename X>
  requires C4<C4I, X> && C3<C3I, X> && C2<C2I, X> && C1<C1I, X>
std::optional<Tree<typename ParamsI::base>>
Denote::freeze(const Tree<typename ParamsI::base> &t) {
  if (std::holds_alternative<typename Tree<typename ParamsI::base>::Leaf>(t.v())) {
    const auto &[b] =
        std::get<typename Tree<typename ParamsI::base>::Leaf>(t.v());
    return option_monad::template ret<Tree<typename ParamsI::base>>(
        Tree<typename ParamsI::base>::leaf(b));
  } else {
    const auto &[kids] =
        std::get<typename Tree<typename ParamsI::base>::Node>(t.v());
    return option_monad::template bind<List<Tree<typename ParamsI::base>>,
                                       Tree<typename ParamsI::base>>(
        map_monad<option_monad, Tree<typename ParamsI::base>,
                  Tree<typename ParamsI::base>>(
            [](const Tree<typename ParamsI::base> &x) {
              return freeze<C4I, C3I, C2I, C1I, ParamsI, X>(x);
            },
            *kids),
        [](const List<Tree<typename ParamsI::base>> &ks) {
          return option_monad::template ret<Tree<typename ParamsI::base>>(
              Tree<typename ParamsI::base>::node(ks));
        });
  }
}
