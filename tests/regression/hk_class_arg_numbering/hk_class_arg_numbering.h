#pragma once
/// @file
/// Crane bug: a class over a *type constructor* reaches its uses with the wrong
/// number of template arguments.
///
/// `run` takes `iM : Iter M`, where `M : Type -> Type`. Its own signature is
/// right -- the carrier resolves to the class parameter's alias template:
///
/// typename *tcI0::template F\<T2\> run(Iter\<_tcI0::F\> x0*, F1 \&\&x1_, const
/// T2 \&x2_).
///
/// What is left is the arity of that carrier everywhere else. In `iter` the
/// erasure helper applies it to two arguments:
///
/// T1\<T2\> iter(Iter\<T1\> iter0, F1 \&\&x, const T2 \&x0) { return
/// iter0(crane_erase_fn\<T1\<std::any, std::any\>\>(x), x0); ^^ `T1` takes one.
///
/// and `run`'s call passes the carrier as a type rather than as the template it
/// is:
///
/// iter\<typename _tcI0::F, T2\>(...) ^^ deduction is not allowed for an alias
/// template member.
///
/// Expected: `crane_erase_fn<std::function<T1<std::any>(std::any)>>` and a
/// template template argument `_tcI0::F`. Actual: error: too many template
/// arguments for template template parameter 'T1' error: template argument for
/// template template parameter must be a class template or type alias template.
///
/// Seen in Vellvm on ITree's `interp`.
///
/// This test also shows `fwd_decl_before_concept`; it is not isolated from it,
/// because the instances here are concept-constrained by construction.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

template <typename I>
concept Functor = requires {
  typename I::template F<crane::obj>;
  {
    I::fmap(std::declval<crane::fn<crane::obj(crane::obj)>>(),
            std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
};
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
struct Nat;

struct HkClassArgNumbering {
  static std::optional<Nat> use(const Nat &n);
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

template <Monad MonadI> struct Functor_Monad {
  template <typename A0> using m = typename MonadI::template m<A0>;
  template <typename A0> using F = typename MonadI::template m<A0>;
  static typename MonadI::template m<crane::obj>
  fmap(crane::fn<crane::obj(crane::obj)> a0,
       typename MonadI::template m<crane::obj> a1);
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F &&x0);
  template <Monad MonadI, typename T, typename U>
  static typename MonadI::template m<U>
  liftM(const std::type_identity_t<crane::fn<U(T)>> &f,
        typename MonadI::template m<T> x);
};

template <Monad MonadI>
typename MonadI::template m<crane::obj>
Functor_Monad<MonadI>::fmap(crane::fn<crane::obj(crane::obj)> a0,
                            typename MonadI::template m<crane::obj> a1) {
  return Monad0::template liftM<MonadI, crane::obj, crane::obj>(a0,
                                                                std::move(a1));
}

struct Monad_option {
  template <typename A0> using m = std::optional<A0>;

  template <typename A0> static std::optional<A0> ret(A0 x) {
    return std::make_optional<A0>(std::move(x));
  }

  template <typename A0, typename A1>
  static std::optional<A1> bind(std::optional<A0> c1,
                                crane::fn<std::optional<A1>(A0)> c2) {
    if (c1.has_value()) {
      const A0 &v = *c1;
      return c2(v);
    }
    return std::optional<A1>();
  }
};

static_assert(Monad<Monad_option>);
template <typename I>
concept Iter = requires {
  typename I::template M<crane::obj>;
  {
    I::template iter<crane::obj>(
        std::declval<crane::fn<typename I::template M<crane::obj>(crane::obj)>>(),
        std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

template <Iter IterI, typename A, typename F>
typename IterI::template M<A> iter(F &&x, const A &x0) {
  return IterI::template iter<A>(x, x0);
}

template <Iter IterI, Functor FunctorI, Monad MonadI, typename R, typename F>
typename IterI::template M<R> run(F &&x, const R &x0) {
  return IterI::template iter<R>(x, x0);
}

struct Iter_option {
  template <typename A0> using M = std::optional<A0>;

  template <typename A0>
  static std::optional<A0> iter(crane::fn<std::optional<A0>(A0)> f, A0 a0) {
    return f(std::move(a0));
  }
};

static_assert(Iter<Iter_option>);

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

template <Monad MonadI, typename T, typename U, typename F>
typename MonadI::template m<U> Monad0::bind(typename MonadI::template m<T> x,
                                            F &&x0) {
  return MonadI::template bind<T, U>(std::move(x), x0);
}

template <Monad MonadI, typename T, typename U>
typename MonadI::template m<U>
Monad0::liftM(const std::type_identity_t<crane::fn<U(T)>> &f,
              typename MonadI::template m<T> x) {
  return MonadI::template bind<T, U>(std::move(x), [=, f = f](const T &x0) {
    return MonadI::template ret<U>(f(x0));
  });
}
