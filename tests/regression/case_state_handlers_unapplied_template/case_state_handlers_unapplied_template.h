#pragma once
/// @file
/// Two handlers answering `stateT nat (itree voidE)` joined by `case_`, in
/// reified mode, interpreted by `interp_state` over a tree triggering `Rd` in
/// the sum. Each handler is passed to `itree_case` as a forwarding lambda
/// instantiated at the box, not eta-expanded against the state the combined
/// handler takes; the combined handler is applied to the event and the state,
/// which `itree_case` hands to a handler declared at `stateT` in two calls; and
/// the event triggered in `cntE +' logE` is held injected on the left side of
/// the sum. `t = 129`, as Rocq computes it. Found by Ephyra (FZ_RANK2).

#include <concepts>
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename I>
concept Functor = requires {
  typename I::template F<crane::obj>;
  {
    I::template fmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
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

struct Functor0 {
  template <Functor FunctorI, typename A, typename B, typename F>
  static typename FunctorI::template F<B>
  fmap(F &&x, typename FunctorI::template F<A> x0);
};

struct Monads {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;

  template <Functor FunctorI, typename T1> struct Functor_stateT {
    template <typename A0>
    using F = crane::fn<typename FunctorI::template F<std::pair<T1, A0>>(T1)>;

    template <typename A0, typename A1>
    static crane::fn<typename FunctorI::template F<std::pair<T1, A1>>(T1)>
    fmap(crane::fn<A1(A0)> f,
         crane::fn<typename FunctorI::template F<std::pair<T1, A0>>(T1)> run) {
      return [=, f = std::move(f), run = std::move(run)](const T1 &s) {
        return FunctorI::template fmap<std::pair<T1, A0>, std::pair<T1, A1>>(
            [=, f = f](const std::pair<T1, A0> &sa) {
              return std::make_pair(sa.first, f(sa.second));
            },
            run(s));
      };
    }
  };

  template <Monad MonadI, typename T1> struct Monad_stateT {
    template <typename A0>
    using m = crane::fn<typename MonadI::template m<std::pair<T1, A0>>(T1)>;

    template <typename A0>
    static crane::fn<typename MonadI::template m<std::pair<T1, A0>>(T1)>
    ret(A0 a) {
      return [=, a = std::move(a)](const T1 &s) {
        return MonadI::template ret<std::pair<T1, A0>>(std::make_pair(s, a));
      };
    }

    template <typename A0, typename A1>
    static crane::fn<typename MonadI::template m<std::pair<T1, A1>>(T1)> bind(
        crane::fn<typename MonadI::template m<std::pair<T1, A0>>(T1)> t0,
        crane::fn<
            crane::fn<typename MonadI::template m<std::pair<T1, A1>>(T1)>(A0)> k) {
      return [=, k = std::move(k), t0 = std::move(t0)](const T1 &s) {
        return MonadI::template bind<std::pair<T1, A0>, std::pair<T1, A1>>(
            t0(s), [=, k = k](const std::pair<T1, A0> &sa) {
              return crane::apply2(k, sa.second, sa.first);
            });
      };
    }
  };
};

/// `iter`: A primitive for general recursion. Iterate a function updating an
/// accumulator `I`, until it produces an output `R`.
template <typename I>
concept MonadIter = requires {
  typename I::template M<crane::obj>;
  {
    I::template iter<crane::obj, crane::obj>(
        std::declval<crane::fn<
            typename I::template M<Sum<crane::obj, crane::obj>>(crane::obj)>>(),
        std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

template <MonadIter MonadIterI, typename R, typename I, typename F>
typename MonadIterI::template M<R> iter(F &&x, const I &x0) {
  return MonadIterI::template iter<R, I>(x, x0);
}

template <Monad _tcI0, MonadIter _tcI1, typename T1> struct MonadIter_stateT0 {
  template <typename CraneA0> using m = typename _tcI0::template m<CraneA0>;
  template <typename CraneA0>
  using M = typename Monads::template stateT<T1, _tcI1::template M, CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static typename Monads::template stateT<T1, _tcI1::template M, CraneA0> iter(
      crane::fn<
          typename Monads::template stateT<T1, _tcI1::template M,
                                           Sum<CraneA1, CraneA0>>(CraneA1)> step,
      CraneA1 i) {
    return [=, i = std::move(i), step = std::move(step)](const T1 &s) {
      return _tcI1::template iter<std::pair<T1, CraneA0>,
                                  std::pair<T1, CraneA1>>(
          [=, step = step](const std::pair<T1, CraneA1> &si) {
            const T1 &s0 = si.first;
            const CraneA1 &i0 = si.second;
            return _tcI0::template bind<
                std::pair<T1, Sum<CraneA1, CraneA0>>,
                Sum<std::pair<T1, CraneA1>, std::pair<T1, CraneA0>>>(
                crane::apply2(step, i0, s0),
                [](const std::pair<T1, Sum<CraneA1, CraneA0>> &si_) {
                  return _tcI0::template ret<
                      Sum<std::pair<T1, CraneA1>, std::pair<T1, CraneA0>>>(
                      [&]() {
                        auto &&_sv = si_.second;
                        if (std::holds_alternative<
                                typename Sum<CraneA1, CraneA0>::Inl>(_sv.v())) {
                          const auto &[i_] =
                              std::get<typename Sum<CraneA1, CraneA0>::Inl>(
                                  _sv.v());
                          return Sum<std::pair<T1, CraneA1>,
                                     std::pair<T1, CraneA0>>::inl(
                              std::make_pair(si_.first, i_));
                        } else {
                          const auto &[r] =
                              std::get<typename Sum<CraneA1, CraneA0>::Inr>(
                                  _sv.v());
                          return Sum<std::pair<T1, CraneA1>,
                                     std::pair<T1, CraneA0>>::inr(
                              std::make_pair(si_.first, r));
                        }
                      }());
                });
          },
          std::make_pair(s, i));
    };
  }
};

struct Interp {
  /// An event handler `E ~> M` defines a monad morphism `itree E ~> M` for any
  /// monad `M` with a loop operator.
  template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
            typename T, typename F>
  static typename MonadIterI::template M<T>
  interp(F &&h, const std::shared_ptr<ITree<T>> &x);
};

struct State {
  /// @tparam _tcI0 instance of class MonadIter
  /// @tparam _tcI1 instance of class Monad
  /// @tparam _tcI2 instance of class Functor
  template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1,
            typename T3, typename T4, typename F0>
  static Monads::stateT<T3, _tcI0::template M, T4>
  interp_state(F0 &&h, std::shared_ptr<ITree<T4>> x);
};

template <typename CraneTcArg>
using crane_carrier_tc_609e8855cd7ad294 = std::shared_ptr<ITree<CraneTcArg>>;

struct CaseStateHandlersUnappliedTemplate {
  enum class CntE { TICK, RD };

  struct logE {
    // DATA
    uint64_t a0;

    // ACCESSORS
    logE clone() const { return {a0}; }

    // CREATORS
    static logE log(uint64_t a0) { return {a0}; }
  };

  struct voidE {
    voidE() = delete;
  };

  template <typename R>
  static std::optional<R> runv(uint64_t fuel,
                               const std::shared_ptr<ITree<R>> &t0) {
    if (fuel == 0) {
      return std::optional<R>();
    }
    uint64_t f = fuel - 1;
    itreeF_t<R> _cs = t0->observe();
    if (std::holds_alternative<typename ITree<R>::Ret>(_cs)) {
      R r = std::get_if<typename ITree<R>::Ret>(&_cs)->value;
      return std::make_optional<R>(std::move(r));
    } else if (std::holds_alternative<typename ITree<R>::Tau>(_cs)) {
      std::shared_ptr<ITree<R>> t_ =
          std::get_if<typename ITree<R>::Tau>(&_cs)->next;
      return runv<R>(f, t_);
    } else {
      auto _x = crane_event_as<crane::obj>(
          std::get_if<typename ITree<R>::Vis>(&_cs)->effect);
      auto _x0 = std::get_if<typename ITree<R>::Vis>(&_cs)->cont;
      throw std::logic_error("absurd case");
    }
  }

  static uint64_t
  obv2(const std::shared_ptr<ITree<std::pair<uint64_t, uint64_t>>> &t0);

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_609e8855cd7ad294, T1>
  hc(CntE e) {
    return [=](uint64_t s)
        -> crane_carrier_tc_609e8855cd7ad294<std::pair<uint64_t, T1>> {
      switch (e) {
      case CntE::TICK: {
        return itree_ret(std::make_pair(s + 1, []() -> T1 {
          if constexpr (crane_convertible<T1, const std::monostate &>) {
            return crane_convert<T1>(std::monostate{});
          } else {
            throw std::logic_error("unreachable: impossible dependent match "
                                   "branch");
          }
        }()));
      }
      case CntE::RD: {
        return itree_ret(std::make_pair(s, [&]() -> T1 {
          if constexpr (crane_convertible<T1, const uint64_t &>) {
            return crane_convert<T1>(s);
          } else {
            throw std::logic_error("unreachable: impossible dependent match "
                                   "branch");
          }
        }()));
      }
      default:
        std::unreachable();
      }
    };
  }

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_609e8855cd7ad294, T1>
  hl(logE e) {
    return [=, e = std::move(e)](uint64_t s) {
      const auto &[n] = e;
      return itree_ret(std::make_pair(s * 3 + n, []() -> T1 {
        if constexpr (crane_convertible<T1, const std::monostate &>) {
          return crane_convert<T1>(std::monostate{});
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }()));
    };
  }

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_609e8855cd7ad294, T1>
  hs(Sum1<CntE, logE, T1> x) {
    return [=, x = std::move(x)](uint64_t x0) {
      return itree_case(
          [](const CntE &a0)
              -> Monads::stateT<uint64_t, crane_carrier_tc_609e8855cd7ad294, crane::obj> {
            return hc<crane::obj>(crane_convert<CntE>(a0));
          },
          [](const logE &a0)
              -> Monads::stateT<uint64_t, crane_carrier_tc_609e8855cd7ad294, crane::obj> {
            return hl<crane::obj>(crane_convert<logE>(a0));
          })(x, x0);
    };
  }

  static inline const uint64_t t = obv2(State::interp_state<
      MonadIter_itree<voidE>, Monad_itree<voidE>, Functor_itree<voidE>,
      Sum1<CntE, logE, crane::obj>, uint64_t, uint64_t>(
      []<typename T>(std::type_identity<T>, Sum1<CntE, logE, T> x) {
        return hs<T>(std::move(x));
      },
      itree_bind(itree_trigger(sum1_inl(CntE::RD)),
                 [](uint64_t x) { return itree_ret(x + 1); }))(UINT64_C(4)));
};

template <Functor FunctorI, typename A, typename B, typename F>
typename FunctorI::template F<B>
Functor0::fmap(F &&x, typename FunctorI::template F<A> x0) {
  return FunctorI::template fmap<A, B>(x, std::move(x0));
}

template <MonadIter MonadIterI, Monad MonadI, Functor FunctorI, typename E,
          typename T, typename F>
typename MonadIterI::template M<T>
Interp::interp(F &&h, const std::shared_ptr<ITree<T>> &x) {
  return MonadIterI::template iter<T, std::shared_ptr<ITree<T>>>(
      [=](const std::shared_ptr<ITree<T>> &t0)
          -> typename MonadIterI::template M<Sum<std::shared_ptr<ITree<T>>, T>> {
        itreeF_t<T> _cs = t0->observe();
        if (std::holds_alternative<typename ITree<T>::Ret>(_cs)) {
          T r = std::get_if<typename ITree<T>::Ret>(&_cs)->value;
          return MonadI::template ret<Sum<std::shared_ptr<ITree<T>>, T>>(
              Sum<std::shared_ptr<ITree<T>>, T>::inr(std::move(r)));
        } else if (std::holds_alternative<typename ITree<T>::Tau>(_cs)) {
          auto t1 = std::get_if<typename ITree<T>::Tau>(&_cs)->next;
          return MonadI::template ret<Sum<std::shared_ptr<ITree<T>>, T>>(
              Sum<std::shared_ptr<ITree<T>>, T>::inl(std::move(t1)));
        } else {
          auto e = crane_event_as<E>(std::get_if<typename ITree<T>::Vis>(&_cs)
                                         ->effect);
          auto k = std::get_if<typename ITree<T>::Vis>(&_cs)->cont;
          return FunctorI::template fmap<crane::obj,
                                         Sum<std::shared_ptr<ITree<T>>, T>>(
              [=, k = std::move(k)](const auto &x0) {
                return Sum<std::shared_ptr<ITree<T>>, T>::inl(k(x0));
              },
              h(std::type_identity<crane::obj>{}, std::move(e)));
        }
      },
      x);
}

template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1, typename T3,
          typename T4, typename F0>
Monads::stateT<T3, _tcI0::template M, T4>
State::interp_state(F0 &&h, std::shared_ptr<ITree<T4>> x) {
  return [=, x = std::move(x)](const T3 &x0) {
    return crane_any_cast<typename _tcI0::template M<std::pair<T3, T4>>>(
        Interp::interp<MonadIter_stateT0<_tcI1, _tcI0, T3>,
                       Monads::Monad_stateT<_tcI1, T3>,
                       Monads::Functor_stateT<_tcI2, T3>, T1, T4>(h, x)(x0));
  };
}
