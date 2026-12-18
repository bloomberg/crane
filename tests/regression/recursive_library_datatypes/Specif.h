#pragma once
/// @file
/// Basic specifications : sets that may contain logical information.

#include "crane_fn.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

namespace Specif {
struct SigTNotations {};

template <typename A, typename P0, typename F>
P0 sig_rect(F &&exist, const A &s) {
  // Precondition: P
  const A &x = s;
  return exist(x);
}

template <typename A, typename P0, typename F>
P0 sig_rec(F &&exist, const A &s) {
  // Precondition: P
  return sig_rect<A, P0>(exist, s);
}

template <typename A, typename P0, typename F>
P0 sig2_rect(F &&exist2, const A &s) {
  const A &x = s;
  return exist2(x);
}

template <typename A, typename P0, typename F>
P0 sig2_rec(F &&exist2, const A &s) {
  return sig2_rect<A, P0>(exist2, s);
}

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &>
  operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &, const P &>
  T1 sigT_rect(F &&existT0) const {
    const auto &[x, p] = *this;
    return existT0(x, p);
  }

  template <typename T1, typename F> T1 sigT_rec(F &&existT0) const {
    return this->template sigT_rect<T1>(existT0);
  }

  A projT1() const {
    const auto &[a, _] = *this;
    return a;
  }

  P projT2() const {
    const auto &[_, h] = *this;
    return h;
  }

  /// `sigT` of a predicate is equivalent to `sig`.
  A sig_of_sigT() const { return this->projT1(); }

  std::pair<A, P> prod_of_sigT() const {
    return std::make_pair(this->projT1(), this->projT2());
  }

  /// Induction principle for `@eq (sigT _)`.
  template <typename T1>
  T1 eq_sigT_rect(const SigT<A, P> &, const T1 &f) const {
    return f;
  }

  template <typename T1>
  T1 eq_sigT_rec(const SigT<A, P> &f, const T1 &p) const {
    return this->template eq_sigT_rect<T1>(f, p);
  }

  /// In order to have a performant `inversion_sigma`, we define specialized
  /// versions for when we have constructors on one or both sides of the
  /// equality.
  template <typename T1>
  T1 eq_sigT_rect_existT_l(const A &u1, const P &u2, const T1 &f) const {
    return SigT<A, P>::existt(u1, u2).template eq_sigT_rect<T1>(*this, f);
  }

  template <typename T1>
  T1 eq_sigT_rect_existT_r(const A &v1, const P &v2, const T1 &f) const {
    return this->template eq_sigT_rect<T1>(SigT<A, P>::existt(v1, v2), f);
  }

  /// We want uncurried versions so `inversion_sigma` can accept intropatterns,
  /// but we use `ex` types for the induction hypothesis to avoid extraction
  /// errors about informative inductive types having Prop instances.
  template <typename T1>
  T1 eq_sigT_rect_uncurried(const SigT<A, P> &v, const T1 &f) const {
    return this->template eq_sigT_rect<T1>(v, [=, f = f]() { return f; }());
  }

  template <typename T1>
  T1 eq_sigT_rec_uncurried(const SigT<A, P> &f, const T1 &p) const {
    return this->template eq_sigT_rect_uncurried<T1>(f, p);
  }
};

template <typename A, typename P, typename Q> struct SigT2 {
  // DATA
  A x;
  P a1;
  Q a2;

  // ACCESSORS
  SigT2<A, P, Q> clone() const { return {x, a1, a2}; }

  template <typename U0, typename U1, typename U2>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &> &&
             crane_convertible<U2, const Q &>
  operator SigT2<U0, U1, U2>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U2 {
              if constexpr (crane_convertible<U2, const Q &>) {
                return crane_convert<U2>(a2);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT2<A, P, Q> existt2(A x, P a1, Q a2) {
    return {std::move(x), std::move(a1), std::move(a2)};
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &, const P &, const Q &>
  T1 sigT2_rect(F &&existT3) const {
    const auto &[x, p, q] = *this;
    return existT3(x, p, q);
  }

  template <typename T1, typename F> T1 sigT2_rec(F &&existT3) const {
    return this->template sigT2_rect<T1>(existT3);
  }

  /// `sigT2` of a predicate can be projected to a `sigT`.
  ///
  /// This allows `projT1` and `projT2` to be usable with `sigT2`.
  ///
  /// The `let` statements occur in the body of the `existT` so that `projT1` of
  /// a coerced `X : sigT2 P Q` will unify with `let (a, _, _) := X in a`.
  SigT<A, P> sigT_of_sigT2() const {
    return SigT<A, P>::existt(
        [&]() {
          const auto &[a, _, _] = *this;
          return a;
        }(),
        [&]() {
          const auto &[_, p, _] = *this;
          return p;
        }());
  }

  Q projT3() const {
    const auto &[_, _, c] = *this;
    return c;
  }

  /// `sigT2` of a predicate is equivalent to `sig2`.
  A sig2_of_sigT2() const { return this->sigT_of_sigT2().projT1(); }

  /// Induction principle for `@eq (sigT2 _ _)`.
  template <typename T1>
  T1 eq_sigT2_rect(const SigT2<A, P, Q> &, const T1 &f) const {
    return f;
  }

  template <typename T1>
  T1 eq_sigT2_rec(const SigT2<A, P, Q> &f, const T1 &p) const {
    return this->template eq_sigT2_rect<T1>(f, p);
  }

  /// In order to have a performant `inversion_sigma`, we define specialized
  /// versions for when we have constructors on one or both sides of the
  /// equality.
  template <typename T1>
  T1 eq_sigT2_rect_existT2_l(const A &u1, const P &u2, const Q &u3,
                             const T1 &f) const {
    return SigT2<A, P, Q>::existt2(u1, u2, u3).template eq_sigT2_rect<T1>(*this,
                                                                          f);
  }

  template <typename T1>
  T1 eq_sigT2_rect_existT2_r(const A &v1, const P &v2, const Q &v3,
                             const T1 &f) const {
    return this->template eq_sigT2_rect<T1>(SigT2<A, P, Q>::existt2(v1, v2, v3),
                                            f);
  }

  /// We want uncurried versions so `inversion_sigma` can accept intropatterns,
  /// but we use `ex2` types for the induction hypothesis to avoid extraction
  /// errors about informative inductive types having Prop instances.
  template <typename T1>
  T1 eq_sigT2_rect_uncurried(const SigT2<A, P, Q> &v, const T1 &f) const {
    return this->template eq_sigT2_rect<T1>(v, [=, f = f]() { return f; }());
  }

  template <typename T1>
  T1 eq_sigT2_rec_uncurried(const SigT2<A, P, Q> &f, const T1 &p) const {
    return this->template eq_sigT2_rect_uncurried<T1>(f, p);
  }
};

/// `sig2` of a predicate can be projected to a `sig`.
///
/// This allows `proj1_sig` and `proj2_sig` to be usable with `sig2`.
///
/// The `let` statements occur in the body of the `exist` so that `proj1_sig` of
/// a coerced `X : sig2 P Q` will unify with `let (a, _, _) := X in a`.
template <typename A> A sig_of_sig2(const A &x) {
  const A &a = x;
  return crane_any_cast<A>(a);
}

template <typename A> SigT<A, crane::obj> sigT_of_sig(const A &x) {
  // Precondition: P
  return SigT<A, crane::obj>::existt(x, crane::obj());
}

template <typename A>
SigT2<A, crane::obj, crane::obj> sigT2_of_sig2(const A &x) {
  return SigT2<A, crane::obj, crane::obj>::existt2(sig_of_sig2<A>(x),
                                                   crane::obj(), crane::obj());
}

template <typename A, typename B>
SigT<A, B> sigT_of_prod(const std::pair<A, B> &p) {
  return SigT<A, B>::existt(p.first, p.second);
}

template <typename A, typename P, typename Q>
Q eq_sigT_rect_existT(const A &u1, const P &u2, const A &v1, const P &v2,
                      const Q &f) {
  return SigT<A, P>::existt(u1, u2)
      .template eq_sigT_rect<Q>(SigT<A, P>::existt(v1, v2), f);
}

/// Induction principle for `@eq (sig _)`.
template <typename A, typename Q>
Q eq_sig_rect(const A &, const A &, const Q &f) {
  // Precondition: (P a)
  // Precondition: (P a)
  return f;
}

template <typename A, typename Q>
Q eq_sig_rec(const A &q, const A &f, const Q &p) {
  // Precondition: (P a)
  // Precondition: (P a)
  return eq_sig_rect<A, Q>(q, f, p);
}

/// In order to have a performant `inversion_sigma`, we define specialized
/// versions for when we have constructors on one or both sides of the equality.
template <typename A, typename Q>
Q eq_sig_rect_exist_l(const A &u1, const A &v, const Q &f) {
  // Precondition: (P a)
  return eq_sig_rect<A, Q>(u1, v, f);
}

template <typename A, typename Q>
Q eq_sig_rect_exist_r(const A &u, const A &v1, const Q &f) {
  // Precondition: (P a)
  return eq_sig_rect<A, Q>(u, v1, f);
}

template <typename A, typename Q>
Q eq_sig_rect_exist(const A &u1, const A &v1, const Q &f) {
  return eq_sig_rect<A, Q>(u1, v1, f);
}

/// We want uncurried versions so `inversion_sigma` can accept intropatterns,
/// but we use `ex` types for the induction hypothesis to avoid extraction
/// errors about informative inductive types having Prop instances.
template <typename A, typename Q>
Q eq_sig_rect_uncurried(const A &u, const A &v, const Q &f) {
  // Precondition: (P a)
  // Precondition: (P a)
  return eq_sig_rect<A, Q>(u, v, [=, f = f]() { return f; }());
}

template <typename A, typename Q>
Q eq_sig_rec_uncurried(const A &q, const A &f, const Q &p) {
  // Precondition: (P a)
  // Precondition: (P a)
  return eq_sig_rect_uncurried<A, Q>(q, f, p);
}

template <typename A, typename P, typename Q, typename R>
R eq_sigT2_rect_existT2(const A &u1, const P &u2, const Q &u3, const A &v1,
                        const P &v2, const Q &v3, const R &f) {
  return SigT2<A, P, Q>::existt2(u1, u2, u3)
      .template eq_sigT2_rect<R>(SigT2<A, P, Q>::existt2(v1, v2, v3), f);
}

/// Induction principle for `@eq (sig2 _ _)`.
template <typename A, typename R>
R eq_sig2_rect(const A &, const A &, const R &f) {
  return f;
}

template <typename A, typename R>
R eq_sig2_rec(const A &r, const A &f, const R &p) {
  return eq_sig2_rect<A, R>(r, f, p);
}

/// In order to have a performant `inversion_sigma`, we define specialized
/// versions for when we have constructors on one or both sides of the equality.
template <typename A, typename R>
R eq_sig2_rect_exist2_l(const A &u1, const A &v, const R &f) {
  return eq_sig2_rect<A, R>(u1, v, f);
}

template <typename A, typename R>
R eq_sig2_rect_exist2_r(const A &u, const A &v1, const R &f) {
  return eq_sig2_rect<A, R>(u, v1, f);
}

template <typename A, typename R>
R eq_sig2_rect_exist2(const A &u1, const A &v1, const R &f) {
  return eq_sig2_rect<A, R>(u1, v1, f);
}

/// We want uncurried versions so `inversion_sigma` can accept intropatterns,
/// but we use `ex2` types for the induction hypothesis to avoid extraction
/// errors about informative inductive types having Prop instances.
template <typename A, typename R>
R eq_sig2_rect_uncurried(const A &u, const A &v, const R &f) {
  return eq_sig2_rect<A, R>(u, v, [=, f = f]() { return f; }());
}

template <typename A, typename R>
R eq_sig2_rec_uncurried(const A &r, const A &f, const R &p) {
  return eq_sig2_rect_uncurried<A, R>(r, f, p);
}

template <typename P> P sumbool_rect(const P &left, const P &right, bool s) {
  if (s) {
    return left;
  }
  return right;
}

template <typename P> P sumbool_rec(const P &left, const P &right, bool s) {
  return sumbool_rect<P>(left, right, s);
}

/// `sumor` is an option type equipped with the justification of why it may not
/// be a regular value.
template <typename A> struct Sumor {
  // TYPES
  struct Inleft {
    A a0;
  };

  struct Inright {};

  using variant_t = std::variant<Inleft, Inright>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sumor() {}

  explicit Sumor(Inleft _v) : v_(std::move(_v)) {}

  explicit Sumor(Inright _v) : v_(_v) {}

  template <typename U>
    requires crane_convertible<A, const U &>
  Sumor(const Sumor<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sumor<U>::Inleft>(_other.v())) {
            const auto &[a0] = std::get<typename Sumor<U>::Inleft>(_other.v());
            return Inleft{[&]() -> A {
              if constexpr (crane_convertible<A, const U &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            return Inright{};
          }
        }()) {}

  static Sumor<A> inleft(A a0) { return Sumor<A>(Inleft{std::move(a0)}); }

  static Sumor<A> inright() { return Sumor<A>(Inright{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  T1 sumor_rect(F &&inleft0, const T1 &inright0) const {
    if (std::holds_alternative<Inright>(this->v())) {
      return inright0;
    }
    const auto &[a] = std::get<Inleft>(this->v());
    return inleft0(a);
  }

  template <typename T1, typename F>
  T1 sumor_rec(F &&inleft0, const T1 &inright0) const {
    return this->template sumor_rect<T1>(inleft0, inright0);
  }
};

template <typename S, typename S_>
crane::fn<S_(S)> Choice(std::type_identity_t<crane::fn<S_(S)>> h) {
  return [=, h = std::move(h)](const S &z) { return h(z); };
}

template <typename S, typename S_, typename R_>
SigT<crane::fn<S_(S)>, crane::fn<R_(S)>>
Choice2(std::type_identity_t<crane::fn<SigT<S_, R_>(S)>> h) {
  return SigT<crane::fn<S_(S)>, crane::fn<R_(S)>>::existt(
      [=](const S &z) { return h(z).projT1(); },
      [=](const S &z) {
        SigT<S_, R_> s = h(z);
        auto &[_, r] = s;
        return std::move(r);
      });
}

template <typename S>
crane::fn<bool(S)> bool_choice(std::type_identity_t<crane::fn<bool(S)>> h) {
  return [=, h = std::move(h)](const S &z) -> bool { return h(z); };
}

template <typename X>
crane::fn<X(uint64_t)> dependent_choice(std::type_identity_t<crane::fn<X(X)>> h,
                                        X x0) {
  auto f_impl = [=, h = std::move(h), x0 = std::move(x0)](auto &_self_f,
                                                          uint64_t n) -> X {
    if (n == 0) {
      return x0;
    }
    uint64_t n_ = n - 1;
    return h(_self_f(_self_f, n_));
  };
  auto f = [=, f_impl = std::move(f_impl)](uint64_t n) -> X {
    return f_impl(f_impl, n);
  };
  return f;
}

template <typename A> using Exc = std::optional<A>;

template <typename A> std::optional<A> value(const A &x) {
  return std::make_optional<A>(x);
}

template <typename T1> const std::optional<T1> error = std::optional<T1>();

template <typename P> P except() { throw std::logic_error("absurd case"); }

template <typename T1>
const T1 absurd_set = [](crane::obj) { return except<T1>(); };
} // namespace Specif
