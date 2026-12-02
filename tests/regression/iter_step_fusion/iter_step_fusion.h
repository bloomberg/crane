#pragma once
/// @file

#include "lazy.h"
#include <cstdint>
#include <utility>
#include <variant>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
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

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// An interaction-tree library in miniature, shaped as coq-itree's: `iter`
/// binds each step's result, and `interp` supplies the step as a literal
/// lambda. Specializing `iter` to that lambda lets each passthrough step build
/// its next node directly instead of a `Ret` for `bind` to take apart;
/// `interp_by_name`, whose step is a definition, is the same interpreter
/// unspecialized.
struct IterStepFusion {
  template <typename R, typename itree> struct itreeF {
    // TYPES
    struct RetF {
      R r;
    };

    struct TauF {
      itree t;
    };

    struct VisF {
      uint64_t e;
      crane::fn<itree(uint64_t)> k;
    };

    using variant_t = std::variant<RetF, TauF, VisF>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    itreeF() {}

    explicit itreeF(RetF _v) : v_(std::move(_v)) {}

    explicit itreeF(TauF _v) : v_(std::move(_v)) {}

    explicit itreeF(VisF _v) : v_(std::move(_v)) {}

    static itreeF<R, itree> retf(R r) {
      return itreeF<R, itree>(RetF{std::move(r)});
    }

    static itreeF<R, itree> tauf(itree t) {
      return itreeF<R, itree>(TauF{std::move(t)});
    }

    static itreeF<R, itree> visf(uint64_t e, crane::fn<itree(uint64_t)> k) {
      return itreeF<R, itree>(VisF{e, std::move(k)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename R> struct itree {
    // TYPES
    template <typename CraneS0 = itree<R>> struct Go_ {
      itreeF<R, CraneS0> _observe;
    };

    using Go = Go_<>;
    using variant_t = std::variant<Go>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    itree() {}

    explicit itree(Go _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit itree(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static itree<R> go(itreeF<R, itree<R>> _observe) {
      return itree<R>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, std::move(_observe)));
    }

    explicit itree(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static itree<R> lazy_(F &&thunk) {
      return itree<R>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename R> static itreeF<R, itree<R>> observe_(const itree<R> &i) {
    const auto &[observe_0] = std::get<typename itree<R>::Go>(i.v());
    return observe_0;
  }

  template <typename R> static itreeF<R, itree<R>> observe(const itree<R> &i) {
    return observe_<R>(i);
  }

  template <typename R> static itree<R> Ret(const R &r) {
    return itree<R>::go(itreeF<R, itree<R>>::retf(r));
  }

  template <typename R> static itree<R> Tau(const itree<R> &t) {
    return itree<R>::go(itreeF<R, itree<R>>::tauf(t));
  }

  template <typename R>
  static itree<R>
  Vis(uint64_t e,
      const std::type_identity_t<crane::fn<itree<R>(uint64_t)>> &k) {
    return itree<R>::go(itreeF<R, itree<R>>::visf(e, k));
  }

  template <typename T, typename U>
  static itree<U> subst(const std::type_identity_t<crane::fn<itree<U>(T)>> &k,
                        const itree<T> &u) {
    auto &&_sv = observe<T>(u);
    if (std::holds_alternative<typename itreeF<T, itree<T>>::RetF>(_sv.v())) {
      const auto &[r] = std::get<typename itreeF<T, itree<T>>::RetF>(_sv.v());
      return itree<U>::lazy_(
          [=, k = k, r = r]() mutable -> itree<U> { return k(r); });
    } else if (
            std::holds_alternative<typename itreeF<T, itree<T>>::TauF>(_sv.v())) {
      const auto &[t] = std::get<typename itreeF<T, itree<T>>::TauF>(_sv.v());
      return itree<U>::lazy_([=, k = k]() mutable -> itree<U> {
        return Tau<U>(subst<T, U>(k, t));
      });
    } else {
      const auto &[e, h] =
          std::get<typename itreeF<T, itree<T>>::VisF>(_sv.v());
      return itree<U>::lazy_([=, h = h, k = k]() mutable -> itree<U> {
        return Vis<U>(e, [=](uint64_t x) { return subst<T, U>(k, h(x)); });
      });
    }
  }

  template <typename T, typename U>
  static itree<U> bind(const itree<T> &u,
                       const std::type_identity_t<crane::fn<itree<U>(T)>> &k) {
    return subst<T, U>(k, u);
  }

  template <typename I, typename R>
  static itree<R>
  iter(const std::type_identity_t<crane::fn<itree<Sum<I, R>>(I)>> &step0,
       const I &i) {
    return bind<Sum<I, R>, R>(
        step0(i), [=, step0 = step0](const Sum<I, R> &lr) -> itree<R> {
          if (std::holds_alternative<typename Sum<I, R>::Inl>(lr.v())) {
            const auto &[l] = std::get<typename Sum<I, R>::Inl>(lr.v());
            return Tau<R>(iter<I, R>(step0, l));
          } else {
            const auto &[r] = std::get<typename Sum<I, R>::Inr>(lr.v());
            return Ret<R>(r);
          }
        });
  }

  template <typename A, typename B>
  static itree<B> fmap(const std::type_identity_t<crane::fn<B(A)>> &f,
                       const itree<A> &t) {
    return bind<A, B>(t, [=, f = f](const A &x) { return Ret<B>(f(x)); });
  }

  /// Specialized: the step is a lambda.
  template <typename R>
  static itree<R> interp(const crane::fn<itree<uint64_t>(uint64_t)> &h,
                         const itree<R> &i) {
    auto &&_sv = observe<R>(i);
    if (std::holds_alternative<typename itreeF<R, itree<R>>::RetF>(_sv.v())) {
      const auto &[r] = std::get<typename itreeF<R, itree<R>>::RetF>(_sv.v());
      return itree<R>::lazy_(
          [=, r = r]() mutable -> itree<R> { return Ret<R>(r); });
    } else if (
            std::holds_alternative<typename itreeF<R, itree<R>>::TauF>(_sv.v())) {
      const auto &[t] = std::get<typename itreeF<R, itree<R>>::TauF>(_sv.v());
      return itree<R>::lazy_(
          [=, h = h]() mutable -> itree<R> { return Tau<R>(interp<R>(h, t)); });
    } else {
      const auto &[e, k] =
          std::get<typename itreeF<R, itree<R>>::VisF>(_sv.v());
      itree<Sum<itree<R>, R>> step0 = fmap<uint64_t, Sum<itree<R>, R>>(
          [=, k = k](uint64_t x) { return Sum<itree<R>, R>::inl(k(x)); },
          h(e));
      return itree<R>::lazy_([=, h = h]() mutable -> itree<R> {
        return bind<Sum<itree<R>, R>, R>(step0, [=](const Sum<itree<R>,
                                                              R> &lr)
                                             -> itree<R> {
                                               if (std::holds_alternative<
                                                       typename Sum<itree<R>,
                                                                    R>::Inl>(
                                                       lr.v())) {
                                                 const auto &[l] =
                                                     std::get<typename Sum<
                                                         itree<R>, R>::Inl>(
                                                         lr.v());
                                                 return Tau<R>(interp<R>(h, l));
                                               } else {
                                                 const auto &[r] =
                                                     std::get<typename Sum<
                                                         itree<R>, R>::Inr>(
                                                         lr.v());
                                                 return Ret<R>(r);
                                               }
                                             });
      });
    }
  }

  /// Not specialized: the same step, by name.
  template <typename R>
  static itree<Sum<itree<R>, R>>
  step(const crane::fn<itree<uint64_t>(uint64_t)> &h, const itree<R> &t) {
    auto &&_sv = observe<R>(t);
    if (std::holds_alternative<typename itreeF<R, itree<R>>::RetF>(_sv.v())) {
      const auto &[r] = std::get<typename itreeF<R, itree<R>>::RetF>(_sv.v());
      return Ret<Sum<itree<R>, R>>(Sum<itree<R>, R>::inr(r));
    } else if (
            std::holds_alternative<typename itreeF<R, itree<R>>::TauF>(_sv.v())) {
      const auto &[t0] = std::get<typename itreeF<R, itree<R>>::TauF>(_sv.v());
      return Ret<Sum<itree<R>, R>>(Sum<itree<R>, R>::inl(t0));
    } else {
      const auto &[e, k] =
          std::get<typename itreeF<R, itree<R>>::VisF>(_sv.v());
      return fmap<uint64_t, Sum<itree<R>, R>>(
          [=, k = k](uint64_t x) { return Sum<itree<R>, R>::inl(k(x)); },
          h(e));
    }
  }

  template <typename R>
  static itree<R> interp_by_name(const crane::fn<itree<uint64_t>(uint64_t)> &h,
                                 const itree<R> &x) {
    return iter<itree<R>, R>(
        [=, h = h](itree<R> _x0) -> itree<Sum<itree<R>, R>> {
          return step<R>(h, _x0);
        },
        x);
  }
};
