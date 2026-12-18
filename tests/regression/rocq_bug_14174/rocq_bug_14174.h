#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct SigTNotations {};

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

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

/// `option A` is the extension of `A` with an extra element `None`.
template <typename A> struct Option {
  // TYPES
  struct Some {
    A a;
  };

  struct None {};

  using variant_t = std::variant<Some, None>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Option() {}

  explicit Option(Some _v) : v_(std::move(_v)) {}

  explicit Option(None _v) : v_(_v) {}

  template <typename U>
    requires crane_convertible<A, const U &>
  Option(const Option<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Option<U>::Some>(_other.v())) {
            const auto &[a] = std::get<typename Option<U>::Some>(_other.v());
            return Some{[&]() -> A {
              if constexpr (crane_convertible<A, const U &>) {
                return crane_convert<A>(a);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            return None{};
          }
        }()) {}

  static Option<A> some(A a) { return Option<A>(Some{std::move(a)}); }

  static Option<A> none() { return Option<A>(None{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `prod A B`, written `A * B`, is the product of `A` and `B`; the pair
/// `pair A B a b` of `a` and `b` is abbreviated `(a,b)`.
template <typename A, typename B> struct Prod {
  // DATA
  A a0;
  B a1;

  // ACCESSORS
  Prod<A, B> clone() const { return {a0, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const B &>
  operator Prod<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const B &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static Prod<A, B> pair(A a0, B a1) { return {std::move(a0), std::move(a1)}; }

  A fst() const {
    const auto &[x, _] = *this;
    return x;
  }

  B snd() const {
    const auto &[_, y] = *this;
    return y;
  }
};

/// `(sig A P)`, or more suggestively `{x:A | P x}`, denotes the subset of
/// elements of the type `A` which satisfy the predicate `P`. Similarly
/// `(sig2 A P Q)`, or `{x:A | P x & Q x}`, denotes the subset of elements of
/// the type `A` which satisfy both `P` and `Q`.
template <typename A> struct Sig {
  // DATA
  A x;

  // ACCESSORS
  Sig<A> clone() const { return {x}; }

  template <typename U>
    requires crane_convertible<U, const A &>
  operator Sig<U>() const {
    return {[&]() -> U {
      if constexpr (crane_convertible<U, const A &>) {
        return crane_convert<U>(x);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static Sig<A> exist(A x) { return {std::move(x)}; }
};

template <typename A> struct Sig2 {
  // DATA
  A x;

  // ACCESSORS
  Sig2<A> clone() const { return {x}; }

  template <typename U>
    requires crane_convertible<U, const A &>
  operator Sig2<U>() const {
    return {[&]() -> U {
      if constexpr (crane_convertible<U, const A &>) {
        return crane_convert<U>(x);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static Sig2<A> exist2(A x) { return {std::move(x)}; }
};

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
};

/// `sumbool` is a boolean type equipped with the justification of their value.
enum class Sumbool { LEFT, RIGHT };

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
};

struct RocqBug14174 {
  struct A {
    /// `(sig A P)`, or more suggestively `{x:A | P x}`, denotes the subset of
    /// elements of the type `A` which satisfy the predicate `P`. Similarly
    /// `(sig2 A P Q)`, or `{x:A | P x & Q x}`, denotes the subset of elements
    /// of the type `A` which satisfy both `P` and `Q`.
    template <typename A> struct sig {
      // DATA
      A x;

      // ACCESSORS
      sig<A> clone() const { return {x}; }

      template <typename U>
        requires crane_convertible<U, const A &>
      operator sig<U>() const {
        return {[&]() -> U {
          if constexpr (crane_convertible<U, const A &>) {
            return crane_convert<U>(x);
          } else {
            throw std::logic_error("unreachable: inactive constructor field at "
                                   "this instantiation");
          }
        }()};
      }

      // CREATORS
      static sig<A> exist(A x) { return {std::move(x)}; }

      template <typename T1>
      T1 eq_sig_rec_uncurried(const sig<A> &f, const T1 &p) const {
        return this->template eq_sig_rect_uncurried<T1>(f, p);
      }

      /// We want uncurried versions so `inversion_sigma` can accept
      /// intropatterns, but we use `ex` types for the induction hypothesis to
      /// avoid extraction errors about informative inductive types having Prop
      /// instances.
      template <typename T1>
      T1 eq_sig_rect_uncurried(const sig<A> &v, const T1 &f) const {
        return this->template eq_sig_rect<T1>(v, [=, f = f]() { return f; }());
      }

      template <typename T1>
      T1 eq_sig_rect_exist_r(const A &v1, const T1 &f) const {
        return this->template eq_sig_rect<T1>(sig<A>::exist(v1), f);
      }

      /// In order to have a performant `inversion_sigma`, we define specialized
      /// versions for when we have constructors on one or both sides of the
      /// equality.
      template <typename T1>
      T1 eq_sig_rect_exist_l(const A &u1, const T1 &f) const {
        return sig<A>::exist(u1).template eq_sig_rect<T1>(*this, f);
      }

      template <typename T1> T1 eq_sig_rec(const sig<A> &f, const T1 &p) const {
        return this->template eq_sig_rect<T1>(f, p);
      }

      /// Induction principle for `@eq (sig _)`.
      template <typename T1> T1 eq_sig_rect(const sig<A> &, const T1 &f) const {
        return f;
      }

      A proj1_sig() const {
        const auto &[a] = *this;
        return a;
      }

      template <typename T1, typename F> T1 sig_rec(F &&exist0) const {
        return this->template sig_rect<T1>(exist0);
      }

      template <typename T1, typename F>
        requires std::is_invocable_r_v<T1, F &, const A &>
      T1 sig_rect(F &&exist0) const {
        const auto &[x] = *this;
        return exist0(x);
      }
    };

    template <typename A> struct sig2 {
      // DATA
      A x;

      // ACCESSORS
      sig2<A> clone() const { return {x}; }

      template <typename U>
        requires crane_convertible<U, const A &>
      operator sig2<U>() const {
        return {[&]() -> U {
          if constexpr (crane_convertible<U, const A &>) {
            return crane_convert<U>(x);
          } else {
            throw std::logic_error("unreachable: inactive constructor field at "
                                   "this instantiation");
          }
        }()};
      }

      // CREATORS
      static sig2<A> exist2(A x) { return {std::move(x)}; }

      template <typename T1>
      T1 eq_sig2_rec_uncurried(const sig2<A> &f, const T1 &p) const {
        return this->template eq_sig2_rect_uncurried<T1>(f, p);
      }

      /// We want uncurried versions so `inversion_sigma` can accept
      /// intropatterns, but we use `ex2` types for the induction hypothesis to
      /// avoid extraction errors about informative inductive types having Prop
      /// instances.
      template <typename T1>
      T1 eq_sig2_rect_uncurried(const sig2<A> &v, const T1 &f) const {
        return this->template eq_sig2_rect<T1>(v, [=, f = f]() { return f; }());
      }

      template <typename T1>
      T1 eq_sig2_rect_exist2_r(const A &v1, const T1 &f) const {
        return this->template eq_sig2_rect<T1>(sig2<A>::exist2(v1), f);
      }

      /// In order to have a performant `inversion_sigma`, we define specialized
      /// versions for when we have constructors on one or both sides of the
      /// equality.
      template <typename T1>
      T1 eq_sig2_rect_exist2_l(const A &u1, const T1 &f) const {
        return sig2<A>::exist2(u1).template eq_sig2_rect<T1>(*this, f);
      }

      template <typename T1>
      T1 eq_sig2_rec(const sig2<A> &f, const T1 &p) const {
        return this->template eq_sig2_rect<T1>(f, p);
      }

      /// Induction principle for `@eq (sig2 _ _)`.
      template <typename T1>
      T1 eq_sig2_rect(const sig2<A> &, const T1 &f) const {
        return f;
      }

      /// `RocqBug14174::A::sig2` of a predicate can be projected to a
      /// `RocqBug14174::A::sig`.
      ///
      /// This allows `RocqBug14174::A::proj1_sig` and
      /// `RocqBug14174::A::proj2_sig` to be usable with
      /// `RocqBug14174::A::sig2`.
      ///
      /// The `let` statements occur in the body of the `exist` so that
      /// `RocqBug14174::A::proj1_sig` of a coerced `X : sig2 P Q` will unify
      /// with `let (a, _, _) := X in a`.
      sig<A> sig_of_sig2() const {
        return sig<A>::exist([&]() {
          const auto &[a] = *this;
          return a;
        }());
      }

      template <typename T1, typename F> T1 sig2_rec(F &&exist3) const {
        return this->template sig2_rect<T1>(exist3);
      }

      template <typename T1, typename F>
        requires std::is_invocable_r_v<T1, F &, const A &>
      T1 sig2_rect(F &&exist3) const {
        const auto &[x] = *this;
        return exist3(x);
      }
    };

    /// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
    /// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
    template <typename A, typename P> struct sigT {
      // DATA
      A x;
      P a1;

      // ACCESSORS
      sigT<A, P> clone() const { return {x, a1}; }

      template <typename U0, typename U1>
        requires crane_convertible<U0, const A &> &&
                 crane_convertible<U1, const P &>
      operator sigT<U0, U1>() const {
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
      static sigT<A, P> existt(A x, P a1) {
        return {std::move(x), std::move(a1)};
      }

      template <typename T1>
      T1 eq_sigT_rec_uncurried(const sigT<A, P> &f, const T1 &p) const {
        return this->template eq_sigT_rect_uncurried<T1>(f, p);
      }

      /// We want uncurried versions so `inversion_sigma` can accept
      /// intropatterns, but we use `ex` types for the induction hypothesis to
      /// avoid extraction errors about informative inductive types having Prop
      /// instances.
      template <typename T1>
      T1 eq_sigT_rect_uncurried(const sigT<A, P> &v, const T1 &f) const {
        return this->template eq_sigT_rect<T1>(v, [=, f = f]() { return f; }());
      }

      template <typename T1>
      T1 eq_sigT_rect_existT_r(const A &v1, const P &v2, const T1 &f) const {
        return this->template eq_sigT_rect<T1>(sigT<A, P>::existt(v1, v2), f);
      }

      /// In order to have a performant `inversion_sigma`, we define specialized
      /// versions for when we have constructors on one or both sides of the
      /// equality.
      template <typename T1>
      T1 eq_sigT_rect_existT_l(const A &u1, const P &u2, const T1 &f) const {
        return sigT<A, P>::existt(u1, u2).template eq_sigT_rect<T1>(*this, f);
      }

      template <typename T1>
      T1 eq_sigT_rec(const sigT<A, P> &f, const T1 &p) const {
        return this->template eq_sigT_rect<T1>(f, p);
      }

      /// Induction principle for `@eq (sigT _)`.
      template <typename T1>
      T1 eq_sigT_rect(const sigT<A, P> &, const T1 &f) const {
        return f;
      }

      Prod<A, P> prod_of_sigT() const {
        return Prod<A, P>::pair(this->projT1(), this->projT2());
      }

      P projT2() const {
        const auto &[_, h] = *this;
        return h;
      }

      A projT1() const {
        const auto &[a, _] = *this;
        return a;
      }

      template <typename T1, typename F> T1 sigT_rec(F &&existT0) const {
        return this->template sigT_rect<T1>(existT0);
      }

      template <typename T1, typename F>
        requires std::is_invocable_r_v<T1, F &, const A &, const P &>
      T1 sigT_rect(F &&existT0) const {
        const auto &[x, p] = *this;
        return existT0(x, p);
      }
    };

    template <typename A, typename P, typename Q> struct sigT2 {
      // DATA
      A x;
      P a1;
      Q a2;

      // ACCESSORS
      sigT2<A, P, Q> clone() const { return {x, a1, a2}; }

      template <typename U0, typename U1, typename U2>
        requires crane_convertible<U0, const A &> &&
                 crane_convertible<U1, const P &> &&
                 crane_convertible<U2, const Q &>
      operator sigT2<U0, U1, U2>() const {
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
      static sigT2<A, P, Q> existt2(A x, P a1, Q a2) {
        return {std::move(x), std::move(a1), std::move(a2)};
      }

      template <typename T1>
      T1 eq_sigT2_rec_uncurried(const sigT2<A, P, Q> &f, const T1 &p) const {
        return this->template eq_sigT2_rect_uncurried<T1>(f, p);
      }

      /// We want uncurried versions so `inversion_sigma` can accept
      /// intropatterns, but we use `ex2` types for the induction hypothesis to
      /// avoid extraction errors about informative inductive types having Prop
      /// instances.
      template <typename T1>
      T1 eq_sigT2_rect_uncurried(const sigT2<A, P, Q> &v, const T1 &f) const {
        return this->template eq_sigT2_rect<T1>(v,
                                                [=, f = f]() { return f; }());
      }

      template <typename T1>
      T1 eq_sigT2_rect_existT2_r(const A &v1, const P &v2, const Q &v3,
                                 const T1 &f) const {
        return this->template eq_sigT2_rect<T1>(
            sigT2<A, P, Q>::existt2(v1, v2, v3), f);
      }

      /// In order to have a performant `inversion_sigma`, we define specialized
      /// versions for when we have constructors on one or both sides of the
      /// equality.
      template <typename T1>
      T1 eq_sigT2_rect_existT2_l(const A &u1, const P &u2, const Q &u3,
                                 const T1 &f) const {
        return sigT2<A, P, Q>::existt2(u1, u2, u3)
            .template eq_sigT2_rect<T1>(*this, f);
      }

      template <typename T1>
      T1 eq_sigT2_rec(const sigT2<A, P, Q> &f, const T1 &p) const {
        return this->template eq_sigT2_rect<T1>(f, p);
      }

      /// Induction principle for `@eq (sigT2 _ _)`.
      template <typename T1>
      T1 eq_sigT2_rect(const sigT2<A, P, Q> &, const T1 &f) const {
        return f;
      }

      Q projT3() const {
        const auto &[_, _, c] = *this;
        return c;
      }

      /// `RocqBug14174::A::sigT2` of a predicate can be projected to a
      /// `RocqBug14174::A::sigT`.
      ///
      /// This allows `RocqBug14174::A::projT1` and `RocqBug14174::A::projT2` to
      /// be usable with `RocqBug14174::A::sigT2`.
      ///
      /// The `let` statements occur in the body of the `existT` so that
      /// `RocqBug14174::A::projT1` of a coerced `X : sigT2 P Q` will unify with
      /// `let (a, _, _) := X in a`.
      sigT<A, P> sigT_of_sigT2() const {
        return sigT<A, P>::existt(
            [&]() {
              const auto &[a, _, _] = *this;
              return a;
            }(),
            [&]() {
              const auto &[_, p, _] = *this;
              return p;
            }());
      }

      template <typename T1, typename F> T1 sigT2_rec(F &&existT3) const {
        return this->template sigT2_rect<T1>(existT3);
      }

      template <typename T1, typename F>
        requires std::is_invocable_r_v<T1, F &, const A &, const P &, const Q &>
      T1 sigT2_rect(F &&existT3) const {
        const auto &[x, p, q] = *this;
        return existT3(x, p, q);
      }
    };

    using SigTNotations = SigTNotations;

    /// `RocqBug14174::A::sigT` of a predicate is equivalent to
    /// `RocqBug14174::A::sig`.
    template <typename A>
    static sig<A> sig_of_sigT(const sigT<A, crane::obj> &x) {
      return sig<A>::exist(x.projT1());
    }

    template <typename A>
    static sigT<A, crane::obj> sigT_of_sig(const sig<A> &x) {
      // Precondition: P
      return sigT<A, crane::obj>::existt(x.proj1_sig(), crane::obj());
    }

    /// `RocqBug14174::A::sigT2` of a predicate is equivalent to
    /// `RocqBug14174::A::sig2`.
    template <typename A>
    static sig2<A> sig2_of_sigT2(const sigT2<A, crane::obj, crane::obj> &x) {
      return sig2<A>::exist2(x.sigT_of_sigT2().projT1());
    }

    template <typename A>
    static sigT2<A, crane::obj, crane::obj> sigT2_of_sig2(const sig2<A> &x) {
      return sigT2<A, crane::obj, crane::obj>::existt2(
          x.sig_of_sig2().proj1_sig(), crane::obj(), crane::obj());
    }

    template <typename A, typename B>
    static sigT<A, B> sigT_of_prod(const Prod<A, B> &p) {
      return sigT<A, B>::existt(p.fst(), p.snd());
    }

    template <typename A, typename P, typename Q>
    static Q eq_sigT_rect_existT(const A &u1, const P &u2, const A &v1,
                                 const P &v2, const Q &f) {
      return sigT<A, P>::existt(u1, u2)
          .template eq_sigT_rect<Q>(sigT<A, P>::existt(v1, v2), f);
    }

    template <typename A, typename Q>
    static Q eq_sig_rect_exist(const A &u1, const A &v1, const Q &f) {
      return sig<A>::exist(u1).template eq_sig_rect<Q>(sig<A>::exist(v1), f);
    }

    template <typename A, typename P, typename Q, typename R>
    static R eq_sigT2_rect_existT2(const A &u1, const P &u2, const Q &u3,
                                   const A &v1, const P &v2, const Q &v3,
                                   const R &f) {
      return sigT2<A, P, Q>::existt2(u1, u2, u3)
          .template eq_sigT2_rect<R>(sigT2<A, P, Q>::existt2(v1, v2, v3), f);
    }

    template <typename A, typename R>
    static R eq_sig2_rect_exist2(const A &u1, const A &v1, const R &f) {
      return sig2<A>::exist2(u1).template eq_sig2_rect<R>(sig2<A>::exist2(v1),
                                                          f);
    }

    /// `RocqBug14174::A::sumbool` is a boolean type equipped with the
    /// justification of their value.
    enum class Sumbool { LEFT, RIGHT };

    template <typename P>
    static P sumbool_rect(const P &left0, const P &right0, Sumbool s) {
      switch (s) {
      case Sumbool::LEFT: {
        return left0;
      }
      case Sumbool::RIGHT: {
        return right0;
      }
      default:
        std::unreachable();
      }
    }

    template <typename P>
    static P sumbool_rec(const P &left0, const P &right0, Sumbool s) {
      return sumbool_rect<P>(left0, right0, s);
    }

    /// `RocqBug14174::A::sumor` is an option type equipped with the
    /// justification of why it may not be a regular value.
    template <typename A> struct sumor {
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
      sumor() {}

      explicit sumor(Inleft _v) : v_(std::move(_v)) {}

      explicit sumor(Inright _v) : v_(_v) {}

      template <typename U>
        requires crane_convertible<A, const U &>
      sumor(const sumor<U> &_other)
          : v_([&]() -> variant_t {
              if (std::holds_alternative<typename sumor<U>::Inleft>(_other.v())) {
                const auto &[a0] =
                    std::get<typename sumor<U>::Inleft>(_other.v());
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

      static sumor<A> inleft(A a0) { return sumor<A>(Inleft{std::move(a0)}); }

      static sumor<A> inright() { return sumor<A>(Inright{}); }

      // MANIPULATORS
      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }

      template <typename T1, typename F>
      T1 sumor_rec(F &&inleft0, const T1 &inright0) const {
        return this->template sumor_rect<T1>(inleft0, inright0);
      }

      template <typename T1, typename F>
        requires std::is_invocable_r_v<T1, F &, const A &>
      T1 sumor_rect(F &&inleft0, const T1 &inright0) const {
        if (std::holds_alternative<Inright>(this->v())) {
          return inright0;
        }
        const auto &[a] = std::get<Inleft>(this->v());
        return inleft0(a);
      }
    };

    template <typename S, typename S_>
    static sig<crane::fn<S_(S)>>
    Choice(std::type_identity_t<crane::fn<sig<S_>(S)>> h) {
      return sig<crane::fn<S_(S)>>::exist(
          [=, h = std::move(h)](const S &z) { return h(z).proj1_sig(); });
    }

    template <typename S, typename S_, typename R_>
    static sigT<crane::fn<S_(S)>, crane::fn<R_(S)>>
    Choice2(std::type_identity_t<crane::fn<sigT<S_, R_>(S)>> h) {
      return sigT<crane::fn<S_(S)>, crane::fn<R_(S)>>::existt(
          [=](const S &z) { return h(z).projT1(); },
          [=](const S &z) {
            sigT<S_, R_> s = h(z);
            auto &[_, r] = s;
            return std::move(r);
          });
    }

    template <typename S>
    static sig<crane::fn<Bool_(S)>>
    bool_choice(std::type_identity_t<crane::fn<Sumbool(S)>> h) {
      return sig<crane::fn<Bool_(S)>>::exist([=, h = std::move(h)](const S &z)
                                                 -> Bool_ {
        switch (h(z)) {
        case Sumbool::LEFT: {
          return Bool_::TRUE_;
        }
        case Sumbool::RIGHT: {
          return Bool_::FALSE_;
        }
        default:
          std::unreachable();
        }
      });
    }

    template <typename X>
    static sig<crane::fn<X(Nat)>>
    dependent_choice(std::type_identity_t<crane::fn<sig<X>(X)>> h, X x0) {
      auto f_impl =
          [=, h = std::move(h), x0 = std::move(x0)](auto &_self_f, Nat n) -> X {
            if (std::holds_alternative<Nat::O>(n.v())) {
              return x0;
            }
            const auto &[n_] = std::get<Nat::S>(n.v());
            return h(_self_f(_self_f, *n_)).proj1_sig();
          };
      auto f = [=, f_impl = std::move(f_impl)](Nat n) -> X {
        return f_impl(f_impl, std::move(n));
      };
      return sig<crane::fn<X(Nat)>>::exist(std::move(f));
    }

    template <typename A> using Exc = Option<A>;

    template <typename A> static Option<A> value(const A &x) {
      return Option<A>::some(x);
    }

    template <typename T1> static const Option<T1> &error() {
      static const Option<T1> v = Option<T1>::none();
      return v;
    }

    template <typename P> static P except() {
      throw std::logic_error("absurd case");
    }

    template <typename T1> static const T1 &absurd_set() {
      static const T1 v = [](crane::obj) { return except<T1>(); };
      return v;
    }
  };
};
