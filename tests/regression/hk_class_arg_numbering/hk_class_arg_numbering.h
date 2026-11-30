#pragma once
/// @file
/// Crane bug: a class over a *type constructor* reaches its uses with the
/// wrong number of template arguments.
///
/// run takes `iM : Iter M`, where `M : Type -> Type`.  Its own signature is
/// right -- the carrier resolves to the class parameter's alias template:
///
/// typename *tcI0::template F\<T2\> run(Iter\<_tcI0::F\> x0*, F1 \&\&x1_,
/// const T2 \&x2_)
///
/// What is left is the arity of that carrier everywhere else.  In iter the
/// erasure helper applies it to two arguments:
///
/// T1\<T2\> iter(Iter\<T1\> iter0, F1 \&\&x, const T2 \&x0) {
/// return iter0(crane_erase_fn\<T1\<std::any, std::any\>\>(x), x0);
/// ^^ `T1` takes one
///
/// and run's call passes the carrier as a type rather than as the template
/// it is:
///
/// iter\<typename _tcI0::F, T2\>(...)
/// ^^ deduction is not allowed for an alias template member
///
/// Expected: `crane_erase_fn<std::function<T1<std::any>(std::any)>>` and a
/// template template argument `_tcI0::F`.
/// Actual:   error: too many template arguments for template template
/// parameter 'T1'
/// error: template argument for template template parameter must be
/// a class template or type alias template
///
/// Seen in Vellvm on ITree's `interp`.
///
/// This test also shows `fwd_decl_before_concept`; it is not isolated from
/// it, because the instances here are concept-constrained by construction.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Monad_option;
struct Nat;
struct Iter_option;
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

struct HkClassArgNumbering {
  static std::optional<Nat> use(const Nat &n);
};

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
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

struct Monad0 {
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2>
  static typename _tcI0::template m<T2> ret(const T2 &x);
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2, typename T3, typename F1>
  static typename _tcI0::template m<T3> bind(typename _tcI0::template m<T2> x,
                                             F1 &&x0);
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2, typename T3>
  static typename _tcI0::template m<T3>
  liftM(const std::type_identity_t<crane::fn<T3(T2)>> &f,
        typename _tcI0::template m<T2> x);
};

template <Monad _tcI0> struct Functor_Monad {
  template <typename CraneA0> using m = typename _tcI0::template m<CraneA0>;
  template <typename CraneA0> using F = typename _tcI0::template m<CraneA0>;

  static typename _tcI0::template m<crane::obj>
  fmap(crane::fn<crane::obj(crane::obj)> a0,
       typename _tcI0::template m<crane::obj> a1) {
    return Monad0::template liftM<_tcI0, crane::obj, crane::obj>(std::move(a0),
                                                                 std::move(a1));
  }
};

struct Monad_option {
  template <typename CraneA0> using m = std::optional<CraneA0>;

  template <typename CraneA0> static std::optional<CraneA0> ret(CraneA0 x) {
    return std::make_optional<CraneA0>(std::move(x));
  }

  template <typename CraneA0, typename CraneA1>
  static std::optional<CraneA1>
  bind(std::optional<CraneA0> c1,
       crane::fn<std::optional<CraneA1>(CraneA0)> c2) {
    if (c1.has_value()) {
      const CraneA0 &v = *c1;
      return c2(v);
    } else {
      return std::optional<CraneA1>();
    }
  }
};

static_assert(Monad<Monad_option>);
template <typename I>
concept Iter = requires {
  typename I::template M<crane::obj>;
  {
    I::template iter<crane::obj>(std::declval<
        crane::fn<typename I::template M<crane::obj>(crane::obj)>>(),
                                 std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

/// @tparam _tcI0 instance of class Iter
template <Iter _tcI0, typename T2, typename F0>
typename _tcI0::template M<T2> iter(F0 &&x, const T2 &x0) {
  return _tcI0::template iter<T2>(x, x0);
}

/// @tparam _tcI0 instance of class Iter
/// @tparam _tcI1 instance of class Functor
/// @tparam _tcI2 instance of class Monad
template <Iter _tcI0, Functor _tcI1, Monad _tcI2, typename T2, typename F0>
typename _tcI0::template M<T2> run(F0 &&x1_, const T2 &x2_) {
  return _tcI0::template iter<T2>(x1_, x2_);
}

struct Iter_option {
  template <typename CraneA0> using M = std::optional<CraneA0>;

  template <typename CraneA0>
  static std::optional<CraneA0>
  iter(crane::fn<std::optional<CraneA0>(CraneA0)> f, CraneA0 a0) {
    return f(std::move(a0));
  }
};

static_assert(Iter<Iter_option>);

template <Monad _tcI0, typename T2>
typename _tcI0::template m<T2> Monad0::ret(const T2 &x) {
  return _tcI0::template ret<T2>(x);
}

template <Monad _tcI0, typename T2, typename T3, typename F1>
typename _tcI0::template m<T3> Monad0::bind(typename _tcI0::template m<T2> x,
                                            F1 &&x0) {
  return _tcI0::template bind<T2, T3>(std::move(x), x0);
}

template <Monad _tcI0, typename T2, typename T3>
typename _tcI0::template m<T3>
Monad0::liftM(const std::type_identity_t<crane::fn<T3(T2)>> &f,
              typename _tcI0::template m<T2> x) {
  return _tcI0::template bind<T2, T3>(std::move(x), [=, f = f](const T2 &x0) {
    return _tcI0::template ret<T3>(f(x0));
  });
}
