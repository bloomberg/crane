#pragma once
/// @file
/// Crane bug (runtime): `interp_state h (interp intr prog)` -- a tree
/// produced by one `interp` (into the source family `TopE`) then
/// interpreted statefully into `BotE` -- converts the source tree to the
/// target family *structurally* instead of interpreting its events.
///
/// It compiles; at run time a `Sum1` converting constructor reaches an
/// alternative the target sum does not have:
/// libc++abi: terminating due to uncaught exception of type
/// std::logic_error: unreachable: inactive constructor field at this
/// instantiation
/// `interp_state h prog` on the same `prog` without the inner `interp`
/// runs correctly (the first visible event is the re-raised `Out 1`).
///
/// Reduced from Vellvm, <tt>Semantics/InterpretationStack\.v</tt>
/// (`interp_mcfg t s := interp_state interp_vellvm_h (interp_intrinsics t) s`,
/// `interp_intrinsics` an `interp` into `MCFGEtop`): with its last compile
/// error hand-fixed, the compiled interpreter dies with this exception,
/// thrown from <tt>Sum1\<ExternalCallE, Sum1\<OOME,
/// \.\.\.\>\>::Sum1\<ExternalCallE, Sum1\<IntrinsicE, \.\.\.\>\></tt> (MCFGEtop
/// -\> MCFGEbot) under ITree::bind, from
/// `Itree<std::any, Dvalue>` made from the `interp_intrinsics` tree
/// (<tt>interp_state\<\.\.\., std::any, FusedS, T1\></tt> writes the source
/// family as
/// `std::any`).

#include "crane_fn.h"
#include "fn.h"
#include "lazy.h"
#include "obj.h"
#include "shared_block.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat;
template <typename A, typename B> struct Sum;
template <typename E1, typename E2, typename X> struct Sum1;
template <typename E, typename R, typename itree> struct ItreeF;
template <typename E, typename R> struct Itree;
template <typename T1> struct Functor_itree;
template <typename T1> struct Monad_itree;
template <typename T1> struct MonadIter_itree;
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

  bool eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a0);
        continue;
      }
    }
    return std::move(*_root);
  }
};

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

  template <typename CraneU0, typename CraneU1>
  Sum(const Sum<CraneU0, CraneU1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<CraneU0, CraneU1>::Inl>(
                  _other.v())) {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const CraneU1 &>) {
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
  /// @tparam _tcI0 instance of class Functor
  template <Functor _tcI0, typename T2, typename T3, typename F0>
  static typename _tcI0::template F<T3> fmap(F0 &&x,
                                             typename _tcI0::template F<T2> x0);
};

struct Monad0 {
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2>
  static typename _tcI0::template m<T2> ret(const T2 &x);
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2, typename T3, typename F1>
  static typename _tcI0::template m<T3> bind(typename _tcI0::template m<T2> x,
                                             F1 &&x0);
};

/// The identity morphism for the object `a : obj` is written `id_ a`.
template <typename obj, typename c> using Id_ = crane::fn<c(obj)>;
/// Given two morphisms `f` and `g` with a common endpoint, their
/// composition (or con(cat)enation) is written `cat f g` or `f >>> g`.
template <typename obj, typename c>
using Cat = crane::fn<c(obj, obj, obj, c, c)>;
/// Case analysis on a sum.
template <typename obj, typename c>
using Case = crane::fn<c(obj, obj, obj, c, c)>;
/// Injection into the left component.
template <typename obj, typename c> using Inl = crane::fn<c(obj, obj)>;
/// Injection into the right component.
template <typename obj, typename c> using Inr = crane::fn<c(obj, obj)>;
template <typename obj, typename c> using ReSum = c;

struct CategoryOps {
  template <typename T1, typename T2>
  static T2 id_(const std::type_identity_t<Id_<T1, T2>> &id_0, const T1 &x0_);
  template <typename T1, typename T2>
  static T2 cat(const std::type_identity_t<Cat<T1, T2>> &cat0, const T1 &x0_,
                const T1 &x1_, const T1 &x2_, const T2 &x3_, const T2 &x4_);
  template <typename T1, typename T2, typename F0>
  static T2 case_(F0 &&_x, const std::type_identity_t<Case<T1, T2>> &case0,
                  const T1 &x0_, const T1 &x1_, const T1 &x2_, const T2 &x3_,
                  const T2 &x4_);
  template <typename T1, typename T2, typename F0>
  static T2 inl_(F0 &&_x, const std::type_identity_t<Inl<T1, T2>> &inl0,
                 const T1 &x0_, const T1 &x1_);
  template <typename T1, typename T2, typename F0>
  static T2 inr_(F0 &&_x, const std::type_identity_t<Inr<T1, T2>> &inr0,
                 const T1 &x0_, const T1 &x1_);
  template <typename T1, typename T2>
  static T2 resum(const T1 &_x, const T1 &_x0, T2 reSum);
  /// The instance weights on ReSum_inl (8) and ReSum_inr (9) are so that,
  /// if you have a list `E +' E +' F` (associated to the right:
  /// `E +' (E +' F)`), then the first one will be picked for the inclusion
  /// `E -< E +' E +' F`.
  template <typename T1, typename T2>
  static ReSum<T1, T2> ReSum_id(const std::type_identity_t<Id_<T1, T2>> &x0_,
                                const T1 &x1_);
  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const T1 &, const T1 &>
  static ReSum<T1, T2> ReSum_inl(F0 &&bif,
                                 const std::type_identity_t<Cat<T1, T2>> &h0,
                                 const std::type_identity_t<Inl<T1, T2>> &h2,
                                 const T1 &a, const T1 &b, const T1 &c, T2 h4);
  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const T1 &, const T1 &>
  static ReSum<T1, T2> ReSum_inr(F0 &&bif,
                                 const std::type_identity_t<Cat<T1, T2>> &h0,
                                 const std::type_identity_t<Inr<T1, T2>> &h3,
                                 const T1 &a, const T1 &b, const T1 &c, T2 h4);
};

/// Sum of type constructors `Type -> Type`.
///
/// `sum1 : (Type -> Type) -> (Type -> Type) -> (Type -> Type)`.
template <typename E1, typename E2, typename X> struct Sum1 {
  // TYPES
  struct Inl1 {
    crane::rebind_t<E1, X> a0;
  };

  struct Inr1 {
    crane::rebind_t<E2, X> a0;
  };

  using variant_t = std::variant<Inl1, Inr1>;
  using crane_family_tag = void;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum1() {}

  explicit Sum1(Inl1 _v) : v_(std::move(_v)) {}

  explicit Sum1(Inr1 _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1, typename CraneU2>
  Sum1(const Sum1<CraneU0, CraneU1, CraneU2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(_other.v())) {
            const auto &[a0] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(
                    _other.v());
            return Inl1{[&]() -> E1 {
              if constexpr (crane_convertible<E1, const CraneU0 &>) {
                return crane_convert<E1>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inr1>(
                    _other.v());
            return Inr1{[&]() -> E2 {
              if constexpr (crane_convertible<E2, const CraneU1 &>) {
                return crane_convert<E2>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum1<E1, E2, X> inl1(crane::rebind_t<E1, X> a0) {
    return Sum1<E1, E2, X>(Inl1{std::move(a0)});
  }

  static Sum1<E1, E2, X> inr1(crane::rebind_t<E2, X> a0) {
    return Sum1<E1, E2, X>(Inr1{std::move(a0)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Monads {
  template <typename s, template <typename> class m, typename a>
  using stateT = crane::fn<m<std::pair<s, a>>(s)>;

  template <Functor _tcI0, typename T1> struct Functor_stateT {
    template <typename CraneA0>
    using F = crane::fn<typename _tcI0::template F<std::pair<T1, CraneA0>>(T1)>;

    template <typename CraneA0, typename CraneA1>
    static crane::fn<typename _tcI0::template F<std::pair<T1, CraneA1>>(T1)>
    fmap(crane::fn<CraneA1(CraneA0)> f,
         crane::fn<typename _tcI0::template F<std::pair<T1, CraneA0>>(T1)> run) {
      return [=, f = std::move(f), run = std::move(run)](const T1 &s) {
        return _tcI0::template fmap<std::pair<T1, CraneA0>,
                                    std::pair<T1, CraneA1>>(
            [=, f = f](const std::pair<T1,
                                       CraneA0> &sa) {
              return std::make_pair(sa.first, f(sa.second));
            },
            run(s));
      };
    }
  };

  template <Monad _tcI0, typename T1> struct Monad_stateT {
    template <typename CraneA0>
    using m = crane::fn<typename _tcI0::template m<std::pair<T1, CraneA0>>(T1)>;

    template <typename CraneA0>
    static crane::fn<typename _tcI0::template m<std::pair<T1, CraneA0>>(T1)>
    ret(CraneA0 a) {
      return [=, a = std::move(a)](const T1 &s) {
        return _tcI0::template ret<std::pair<T1, CraneA0>>(std::make_pair(s,
                                                                          a));
      };
    }

    template <typename CraneA0, typename CraneA1>
    static crane::fn<typename _tcI0::template m<std::pair<T1, CraneA1>>(T1)>
    bind(
        crane::fn<typename _tcI0::template m<std::pair<T1, CraneA0>>(T1)> t,
        crane::fn<crane::fn<
            typename _tcI0::template m<std::pair<T1, CraneA1>>(T1)>(CraneA0)> k) {
      return [=, k = std::move(k), t = std::move(t)](const T1 &s) {
        return _tcI0::template bind<std::pair<T1, CraneA0>,
                                    std::pair<T1, CraneA1>>(
            t(s), [=, k = k](const std::pair<T1,
                                             CraneA0> &sa) {
                    return crane::apply2(k, sa.second, sa.first);
                  });
      };
    }
  };
};

/// iter: A primitive for general recursion.
/// Iterate a function updating an accumulator `I`, until it produces
/// an output `R`.
template <typename I>
concept MonadIter = requires {
  typename I::template M<crane::obj>;
  {
    I::template iter<crane::obj, crane::obj>(std::declval<crane::fn<
        typename I::template M<Sum<crane::obj, crane::obj>>(crane::obj)>>(),
                                             std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

/// @tparam _tcI0 instance of class MonadIter
template <MonadIter _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template M<T2> iter(F0 &&x, const T3 &x0) {
  return _tcI0::template iter<T2, T3>(x, x0);
}

template <Monad _tcI0, MonadIter _tcI1, typename T1> struct MonadIter_stateT0 {
  template <typename CraneA0> using m = typename _tcI0::template m<CraneA0>;
  template <typename CraneA0>
  using M = typename Monads::template stateT<T1, _tcI1::template M, CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static typename Monads::template stateT<T1, _tcI1::template M, CraneA0>
  iter(crane::fn<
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
                          const auto &[a0] =
                              std::get<typename Sum<CraneA1, CraneA0>::Inl>(
                                  _sv.v());
                          return Sum<std::pair<T1, CraneA1>,
                                     std::pair<T1, CraneA0>>::inl(
                              std::make_pair(si_.first, a0));
                        } else {
                          const auto &[a0] =
                              std::get<typename Sum<CraneA1, CraneA0>::Inr>(
                                  _sv.v());
                          return Sum<std::pair<T1, CraneA1>,
                                     std::pair<T1, CraneA0>>::inr(
                              std::make_pair(si_.first, a0));
                        }
                      }());
                });
          },
          std::make_pair(s, i));
    };
  }
};

/// The name of the category.
template <typename e, typename f> using IFun = crane::fn<f(e)>;

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
  /// Function composition.
  static crane::obj Cat_IFun(const IFun<crane::obj, crane::obj> &f1,
                             const IFun<crane::obj, crane::obj> &f2,
                             crane::obj e);
  /// The coproduct is case analysis on sums.
  template <typename T1, typename T2, typename T4, typename F0, typename F1>
  static std::invoke_result_t<F0 &, std::type_identity<T4>,
                              crane::rebind_t<T1, T4> &>
  case_sum1(F0 &&f, F1 &&g, const Sum1<T1, T2, T4> &ab);
  static crane::obj Case_sum1(IFun<crane::obj, crane::obj> x,
                              IFun<crane::obj, crane::obj> x0, crane::obj x1);
  static crane::obj Inl_sum1(crane::obj x);
  static crane::obj Inr_sum1(crane::obj x);
};

/// The type itree is defined as the final coalgebra ("greatest
/// fixed point") of the functor itreeF.
template <typename E, typename R, typename itree> struct ItreeF {
  // TYPES
  struct RetF {
    R r;
  };

  struct TauF {
    itree t;
  };

  struct VisF {
    E x;
    crane::fn<itree(crane::obj)> e;
  };

  using variant_t = std::variant<RetF, TauF, VisF>;
  using crane_family_tag = void;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  ItreeF() {}

  explicit ItreeF(RetF _v) : v_(std::move(_v)) {}

  explicit ItreeF(TauF _v) : v_(std::move(_v)) {}

  explicit ItreeF(VisF _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1, typename CraneU2>
  ItreeF(const ItreeF<CraneU0, CraneU1, CraneU2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename ItreeF<CraneU0, CraneU1, CraneU2>::RetF>(_other.v())) {
            const auto &[r] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::RetF>(
                    _other.v());
            return RetF{[&]() -> R {
              if constexpr (crane_convertible<R, const CraneU1 &>) {
                return crane_convert<R>(r);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else if (
              std::holds_alternative<
                  typename ItreeF<CraneU0, CraneU1, CraneU2>::TauF>(_other.v())) {
            const auto &[t] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::TauF>(
                    _other.v());
            return TauF{[&]() -> itree {
              if constexpr (crane_convertible<itree, const CraneU2 &>) {
                return crane_convert<itree>(t);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[x, e] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::VisF>(
                    _other.v());
            return VisF{
                [&]() -> E {
                  if constexpr (crane_convertible<E, const CraneU0 &>) {
                    return crane_convert<E>(x);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                crane_convert<crane::fn<itree(crane::obj)>>(e)};
          }
        }()) {}

  static ItreeF<E, R, itree> retf(R r) {
    return ItreeF<E, R, itree>(RetF{std::move(r)});
  }

  static ItreeF<E, R, itree> tauf(itree t) {
    return ItreeF<E, R, itree>(TauF{std::move(t)});
  }

  static ItreeF<E, R, itree> visf(E x, crane::fn<itree(crane::obj)> e) {
    return ItreeF<E, R, itree>(VisF{std::move(x), std::move(e)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// We define non-recursive types such as itreeF using the `Variant`
/// command. The main practical difference from `Inductive` is that
/// `Variant` does not generate any induction schemes (which are
/// unnecessary).
template <typename E, typename R> struct Itree {
  // TYPES
  template <typename CraneS0 = Itree<E, R>> struct Go_ {
    ItreeF<E, R, CraneS0> _observe;
  };

  using Go = Go_<>;
  using variant_t = std::variant<Go>;
  using crane_family_tag = void;

private:
  // DATA
  crane::lazy<variant_t> lazy_v_;

public:
  // CREATORS
  Itree() {}

  explicit Itree(Go _v)
      : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

  template <typename CraneU0, typename CraneU1>
  Itree(const Itree<CraneU0, CraneU1> &_other)
      : lazy_v_(crane::lazy<variant_t>::converted_from(
      _other.lazy_cell(), [=]() -> variant_t {
        const auto &[_observe] =
            std::get<typename Itree<CraneU0, CraneU1>::Go>(_other.v());
        return Go{crane_convert<ItreeF<E, R, Itree<E, R>>>(_observe)};
      })) {}

  explicit Itree(crane::fn<variant_t()> _thunk)
      : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

  static Itree<E, R> go(ItreeF<E, R, Itree<E, R>> _observe) {
    return Itree<E, R>(crane::lazy<variant_t>(
        std::in_place, std::in_place_index<0>, std::move(_observe)));
  }

  explicit Itree(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

  template <typename F> static Itree<E, R> lazy_(F &&thunk) {
    return Itree<E, R>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
  }

  // ACCESSORS
  const variant_t &v() const { return lazy_v_.force(); }

  const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }

  /// We wrap the primitive projection observe_ in a function
  /// observe.
  const ItreeF<E, R, Itree<E, R>> &observe() const & {
    const auto &[_observe] = std::get<typename Itree<E, R>::Go>(this->v());
    return _observe;
  }

  /// We wrap the primitive projection observe_ in a function
  /// observe.
  ItreeF<E, R, Itree<E, R>> observe() const && {
    const auto &[_observe] = std::get<typename Itree<E, R>::Go>(this->v());
    return _observe;
  }
};

/// These are meant to be imported qualified, e.g., ITree::bind,
/// ITree::trigger, to avoid ambiguity with identifiers of the same
/// name (some of which are overloaded generalizations of these).
struct ITree {
  /// ITree::bind: monadic composition, tree substitution, sequencing of
  /// computations. `bind t k` is also denoted by `t >>= k` and using
  /// "do-notation" `x <- t ;; k x`.
  template <typename T1, typename T2, typename T3>
  static Itree<T1, T3>
  subst(std::type_identity_t<crane::fn<Itree<T1, T3>(T2)>> k,
        const Itree<T1, T2> &u) {
    auto &&_sv = u.observe();
    if (std::holds_alternative<typename ItreeF<T1, T2, Itree<T1, T2>>::RetF>(
            _sv.v())) {
      const auto &[r0] =
          std::get<typename ItreeF<T1, T2, Itree<T1, T2>>::RetF>(_sv.v());
      return k(r0);
    } else if (
        std::holds_alternative<typename ItreeF<T1, T2, Itree<T1, T2>>::TauF>(
            _sv.v())) {
      const auto &[t0] =
          std::get<typename ItreeF<T1, T2, Itree<T1, T2>>::TauF>(_sv.v());
      return Itree<T1, T3>::lazy_(
          [=, k = std::move(k)]() mutable -> typename Itree<T1,
                                                            T3>::Go {
            return {ItreeF<T1, T3, Itree<T1, T3>>::tauf(
                subst<T1, T2, T3>(std::move(k), t0))};
          });
    } else {
      const auto &[x, e0] =
          std::get<typename ItreeF<T1, T2, Itree<T1, T2>>::VisF>(_sv.v());
      return Itree<T1, T3>::go(ItreeF<T1, T3, Itree<T1, T3>>::visf(
          x,
          crane::fn<Itree<T1, T3>(crane::obj)>([=, e0 = e0, k = std::move(k)](
              const crane::obj &x0) -> Itree<T1, T3> {
            return subst<T1, T2, T3>(k, crane_call_erased(e0, x0));
          })));
    }
  }

  template <typename T1, typename T2, typename T3>
  static Itree<T1, T3>
  bind(const Itree<T1, T2> &u,
       std::type_identity_t<crane::fn<Itree<T1, T3>(T2)>> k) {
    return subst<T1, T2, T3>(std::move(k), u);
  }

  template <typename T1, typename T2, typename T3>
  static Itree<T1, T2>
  iter(const std::type_identity_t<crane::fn<Itree<T1, Sum<T3, T2>>(T3)>> &step,
       const T3 &i) {
    return bind<T1, Sum<T3, T2>, T2>(
        step(i), [=, step = step](const Sum<T3, T2> &lr) -> Itree<T1, T2> {
          if (std::holds_alternative<typename Sum<T3, T2>::Inl>(lr.v())) {
            const auto &[a0] = std::get<typename Sum<T3, T2>::Inl>(lr.v());
            return Itree<T1, T2>::lazy_(
                [=, a0 = a0, step = step]() mutable -> typename Itree<T1,
                                                                      T2>::Go {
                  return {ItreeF<T1, T2, Itree<T1, T2>>::tauf(
                      iter<T1, T2, T3>(step, a0))};
                });
          } else {
            const auto &[a0] = std::get<typename Sum<T3, T2>::Inr>(lr.v());
            return Itree<T1, T2>::go(ItreeF<T1, T2, Itree<T1, T2>>::retf(a0));
          }
        });
  }

  /// Functorial map (`fmap` in Haskell)
  template <typename T1, typename T2, typename T3>
  static Itree<T1, T3> map(const std::type_identity_t<crane::fn<T3(T2)>> &f,
                           const Itree<T1, T2> &t) {
    return bind<T1, T2, T3>(t, [=, f = f](const T2 &x) {
      return Itree<T1, T3>::go(ItreeF<T1, T3, Itree<T1, T3>>::retf(f(x)));
    });
  }

  /// Atomic itrees triggering a single event.
  template <typename T1, typename T2>
  static Itree<T1, T2> trigger(crane::rebind_t<T1, T2> e) {
    return Itree<T1, T2>::go(ItreeF<T1, T2, Itree<T1, T2>>::visf(
        std::move(e),
        crane::fn<Itree<T1, T2>(crane::obj)>([](const crane::obj &x)
                                                 -> Itree<T1, T2> {
          return Itree<T1, T2>::go(
              ItreeF<T1, T2, Itree<T1, T2>>::retf(crane_any_cast<T2>(x)));
        })));
  }
};

template <typename T1> struct Functor_itree {
  template <typename CraneA0> using F = Itree<T1, CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Itree<T1, CraneA1> fmap(crane::fn<CraneA1(CraneA0)> a0,
                                 Itree<T1, CraneA0> a1) {
    return ITree::template map<T1, CraneA0, CraneA1>(std::move(a0), a1);
  }
};

template <typename T1> struct Monad_itree {
  template <typename CraneA0> using m = Itree<T1, CraneA0>;

  template <typename CraneA0> static Itree<T1, CraneA0> ret(CraneA0 x) {
    return Itree<T1, CraneA0>::go(
        ItreeF<T1, CraneA0, Itree<T1, CraneA0>>::retf(std::move(x)));
  }

  template <typename CraneA0, typename CraneA1>
  static Itree<T1, CraneA1> bind(Itree<T1, CraneA0> a0,
                                 crane::fn<Itree<T1, CraneA1>(CraneA0)> a1) {
    return ITree::template bind<T1, CraneA0, CraneA1>(a0, std::move(a1));
  }
};

template <typename T1> struct MonadIter_itree {
  template <typename CraneA0> using M = Itree<T1, CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Itree<T1, CraneA0>
  iter(crane::fn<Itree<T1, Sum<CraneA1, CraneA0>>(CraneA1)> a0, CraneA1 a1) {
    return ITree::template iter<T1, CraneA0, CraneA1>(std::move(a0),
                                                      std::move(a1));
  }
};

struct Subevent {
  template <typename T1, typename T2, typename T3>
  static crane::rebind_t<T2, T3>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0,
           crane::rebind_t<T1, T3> x);
};

struct Interp {
  /// An event handler `E ~> M` defines a monad morphism
  /// `itree E ~> M` for any monad `M` with a loop operator.
  ///
  /// @tparam _tcI0 instance of class MonadIter
  /// @tparam _tcI1 instance of class Monad
  /// @tparam _tcI2 instance of class Functor
  template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1,
            typename T3, typename F0>
  static typename _tcI0::template M<T3> interp(F0 &&h0,
                                               const Itree<T1, T3> &x0_);
};

struct State {
  /// @tparam _tcI0 instance of class MonadIter
  /// @tparam _tcI1 instance of class Monad
  /// @tparam _tcI2 instance of class Functor
  template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1,
            typename T3, typename T4, typename F0>
  static Monads::template stateT<T3, _tcI0::template M, T4>
  interp_state(F0 &&h0, Itree<T1, T4> x);
};

struct InterpStateAfterInterp {
  enum class GetE { GET };

  struct outE {
    // DATA
    Nat a0;

    // ACCESSORS
    outE clone() const { return {a0}; }

    // CREATORS
    static outE out(Nat a0) { return {std::move(a0)}; }
  };

  struct noE {
    noE() = delete;
  };

  template <typename x> using TopE = Sum1<GetE, outE, x>;
  template <typename x> using BotE = Sum1<outE, noE, x>;
  static inline const Itree<TopE<crane::obj>, Nat> prog = []() {
    return ITree::template bind<TopE<crane::obj>, Nat, Nat>(
        ITree::template trigger<TopE<crane::obj>, Nat>(
            Subevent::template subevent<GetE, Sum1<GetE, outE, crane::obj>,
                                        Nat>(
                CategoryOps::template ReSum_inl<
                    crane::obj, crane::fn<crane::obj(crane::obj)>>(
                    [](const auto &, const auto &) { return crane::obj(); },
                    [](crane::obj, crane::obj, crane::obj, const auto &x,
                       crane::fn<crane::obj(crane::obj)> x0) {
                      return [=, x0 = std::move(x0)](crane::obj _x0)
                          -> crane::obj {
                        return Function::Cat_IFun(
                            x, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                   std::move(x0)),
                            _x0);
                      };
                    },
                    [](crane::obj,
                       crane::obj) {
                      return crane_erase_global<Function::Inl_sum1,
                                                crane::obj>();
                    },
                    crane::obj(),
                    crane::obj(),
                    crane::obj(),
                    CategoryOps::template ReSum_id<
                        crane::obj, crane::fn<crane::obj(crane::obj)>>(
                        [](crane::obj) {
                          return crane_erase_global<Function::Id_IFun,
                                                    crane::obj>();
                        },
                        crane::obj())),
                GetE::GET)),
        [](const Nat &x) {
          // Built on the first call and immortal: every thread reads it without
          // touching its counts.
          static const auto resum_inl =
              crane::immortal(CategoryOps::template ReSum_inl<
                  crane::obj, crane::fn<crane::obj(crane::obj)>>(
                  [](const auto &, const auto &) { return crane::obj(); },
                  [](crane::obj, crane::obj, crane::obj, const auto &x0,
                     crane::fn<crane::obj(crane::obj)> x1) {
                    return [=, x1 = std::move(x1)](crane::obj _x0)
                        -> crane::obj {
                      return Function::Cat_IFun(
                          x0, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                  std::move(x1)),
                          _x0);
                    };
                  },
                  [](crane::obj,
                     crane::obj) {
                    return crane_erase_global<Function::Inl_sum1, crane::obj>();
                  },
                  crane::obj(),
                  crane::obj(),
                  crane::obj(),
                  CategoryOps::template ReSum_id<
                      crane::obj, crane::fn<crane::obj(crane::obj)>>(
                      [](crane::obj) {
                        return crane_erase_global<Function::Id_IFun,
                                                  crane::obj>();
                      },
                      crane::obj())));
          static const auto resum_inr =
              crane::immortal(CategoryOps::template ReSum_inr<
                  crane::obj, crane::fn<crane::obj(crane::obj)>>(
                  [](const auto &, const auto &) { return crane::obj(); },
                  [](crane::obj, crane::obj, crane::obj, const auto &x0,
                     crane::fn<crane::obj(crane::obj)> x1) {
                    return [=, x1 = std::move(x1)](crane::obj _x0)
                        -> crane::obj {
                      return Function::Cat_IFun(
                          x0, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                  std::move(x1)),
                          _x0);
                    };
                  },
                  [](crane::obj,
                     crane::obj) {
                    return crane_erase_global<Function::Inr_sum1, crane::obj>();
                  },
                  crane::obj(),
                  crane::obj(),
                  crane::obj(),
                  CategoryOps::template ReSum_id<
                      crane::obj, crane::fn<crane::obj(crane::obj)>>(
                      [](crane::obj) {
                        return crane_erase_global<Function::Id_IFun,
                                                  crane::obj>();
                      },
                      crane::obj())));
          return ITree::template bind<TopE<crane::obj>, std::monostate, Nat>(
              ITree::template trigger<TopE<crane::obj>, std::monostate>(
                  Subevent::template subevent<
                      outE, Sum1<GetE, outE, crane::obj>, std::monostate>(
                      resum_inr, outE::out(x))),
              [=, x = x](std::monostate) {
                return ITree::template bind<TopE<crane::obj>, Nat, Nat>(
                    ITree::template trigger<TopE<crane::obj>, Nat>(
                        Subevent::template subevent<
                            GetE, Sum1<GetE, outE, crane::obj>, Nat>(resum_inl,
                                                                     GetE::GET)),
                    [=, x = x](Nat y) {
                      return Itree<TopE<crane::obj>, Nat>::go(
                          ItreeF<TopE<crane::obj>, Nat,
                                 Itree<TopE<crane::obj>, Nat>>::retf(
                              x.add(std::move(y))));
                    });
              });
        });
  }();
  template <typename CraneTcArg>
  using crane_carrier_tc_e4b67e60f94a9e42 = Itree<BotE<crane::obj>, CraneTcArg>;

  template <typename T1>
  static Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, T1>
  h_get(GetE) {
    return [](const Nat &s) {
      return Itree<BotE<crane::obj>, std::pair<Nat, T1>>::go(
          ItreeF<BotE<crane::obj>, std::pair<Nat, T1>,
                 Itree<BotE<crane::obj>, std::pair<Nat, T1>>>::retf(
              std::make_pair(Nat::s(s), s)));
    };
  }

  template <typename T1 = void, typename T2, typename CraneP0>
  static Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, T2>
  pass(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0, CraneP0 e) {
    return [=, e = std::move(e), h0 = std::move(h0)](const Nat &s) {
      return ITree::template bind<BotE<crane::obj>, T2, std::pair<Nat, T2>>(
          ITree::template trigger<BotE<crane::obj>, T2>(
              Subevent::template subevent<crane::obj,
                                          Sum1<outE, noE, crane::obj>, T2>(h0,
                                                                           e)),
          [=, s = s](const T2 &r) {
            return Itree<BotE<crane::obj>, std::pair<Nat, T2>>::go(
                ItreeF<BotE<crane::obj>, std::pair<Nat, T2>,
                       Itree<BotE<crane::obj>, std::pair<Nat, T2>>>::retf(
                    std::make_pair(s, r)));
          });
    };
  }

  template <typename T1>
  static Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, T1>
  h(Sum1<GetE, outE, T1> x) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto case_1 = crane::immortal(CategoryOps::template case_<
        crane::obj, crane::fn<crane::obj(crane::obj)>>(
        [](const auto &, const auto &) { return crane::obj(); },
        [](crane::obj, crane::obj, crane::obj, const auto &x1,
           crane::fn<crane::obj(crane::obj)> x2) {
          return [=, x2 = std::move(x2)](crane::obj _x0) -> crane::obj {
            return Function::Case_sum1(
                x1,
                crane::any_cast<IFun<crane::obj, crane::obj>>(std::move(x2)),
                _x0);
          };
        },
        crane::obj(),
        crane::obj(),
        crane::obj(),
        crane_erase_fn<crane::obj>(
            [](const GetE &a0)
                -> Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, crane::obj> {
              return h_get<crane::obj>(crane_convert<GetE>(a0));
            }),
        crane_erase_fn<crane::obj>([]() {
          return [](outE _x0)
              -> Monads::template stateT<Nat, crane_carrier_tc_e4b67e60f94a9e42, crane::obj> {
            return pass<void, crane::obj>(
                CategoryOps::template ReSum_inl<
                    crane::obj, crane::fn<crane::obj(crane::obj)>>(
                    [](const auto &, const auto &) { return crane::obj(); },
                    [](crane::obj, crane::obj, crane::obj, const auto &x1,
                       crane::fn<crane::obj(crane::obj)> x2) {
                      return [=, x2 = std::move(x2)](crane::obj _x0)
                          -> crane::obj {
                        return Function::Cat_IFun(
                            x1, crane::any_cast<IFun<crane::obj, crane::obj>>(
                                    std::move(x2)),
                            _x0);
                      };
                    },
                    [](crane::obj,
                       crane::obj) {
                      return crane_erase_global<Function::Inl_sum1,
                                                crane::obj>();
                    },
                    crane::obj(),
                    crane::obj(),
                    crane::obj(),
                    CategoryOps::template ReSum_id<
                        crane::obj, crane::fn<crane::obj(crane::obj)>>(
                        [](crane::obj) {
                          return crane_erase_global<Function::Id_IFun,
                                                    crane::obj>();
                        },
                        crane::obj())),
                _x0);
          };
        }())));
    return [=, x = std::move(x)](Nat x0) {
      return crane_convert<Itree<BotE<crane::obj>, std::pair<Nat, T1>>>(
          crane_any_cast<crane::fn<
              Itree<BotE<crane::obj>, std::pair<Nat, crane::obj>>(Nat)>>(
              case_1(Sum1<crane::obj, crane::obj, crane::obj>(x)))(
              std::move(x0)));
    };
  }

  template <typename T1>
  static Itree<TopE<crane::obj>, T1> intr(Sum1<GetE, outE, T1> e) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto resum_id = crane::immortal(CategoryOps::template ReSum_id<
        crane::obj, crane::fn<crane::obj(crane::obj)>>(
        [](crane::obj) {
          return crane_erase_global<Function::Id_IFun, crane::obj>();
        },
        crane::obj()));
    return ITree::template trigger<TopE<crane::obj>, T1>(
        Subevent::template subevent<Sum1<GetE, outE, crane::obj>,
                                    Sum1<GetE, outE, crane::obj>, T1>(
            resum_id, std::move(e)));
  }

  static inline const Itree<BotE<crane::obj>, std::pair<Nat, Nat>> out =
      State::template interp_state<
          MonadIter_itree<BotE<crane::obj>>, Monad_itree<BotE<crane::obj>>,
          Functor_itree<BotE<crane::obj>>, TopE<crane::obj>, Nat, Nat>(
          []<typename T>(std::type_identity<T>,
                         TopE<T> x0_) { return h<T>(std::move(x0_)); },
          Interp::template interp<
              MonadIter_itree<TopE<crane::obj>>, Monad_itree<TopE<crane::obj>>,
              Functor_itree<TopE<crane::obj>>, TopE<crane::obj>, Nat>(
              []<typename T>(std::type_identity<T>,
                             TopE<T> x0_) { return intr<T>(std::move(x0_)); },
              prog))(Nat::s(Nat::o()));
  static std::optional<Nat>
  first_out(const Nat &fuel,
            const Itree<Sum1<outE, noE, crane::obj>, std::pair<Nat, Nat>> &t);
  static inline const bool is_one = []() -> bool {
    auto _cs = []() {
      auto _lit0 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))))))))))))))))))))))))));
      auto _lit1 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit0)))))))))))))))))))))))))))))));
      auto _lit2 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit1)))))))))))))))))))))))))))))));
      auto _lit3 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit2)))))))))))))))))))))))))))))));
      auto _lit4 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit3)))))))))))))))))))))))))))))));
      auto _lit5 =
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit4)))))))))))))))))))))))))))))));
      return first_out(
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(std::move(_lit5))))))))))))))))))))),
          out);
    }();
    if (_cs.has_value()) {
      const Nat &n = *_cs;
      return n.eqb(Nat::s(Nat::o()));
    } else {
      return false;
    }
  }();
};

template <Functor _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template F<T3>
Functor0::fmap(F0 &&x, typename _tcI0::template F<T2> x0) {
  return _tcI0::template fmap<T2, T3>(x, std::move(x0));
}

template <Monad _tcI0, typename T2>
typename _tcI0::template m<T2> Monad0::ret(const T2 &x) {
  return _tcI0::template ret<T2>(x);
}

template <Monad _tcI0, typename T2, typename T3, typename F1>
typename _tcI0::template m<T3> Monad0::bind(typename _tcI0::template m<T2> x,
                                            F1 &&x0) {
  return _tcI0::template bind<T2, T3>(std::move(x), x0);
}

template <typename T1, typename T2>
T2 CategoryOps::id_(const std::type_identity_t<Id_<T1, T2>> &id_0,
                    const T1 &x0_) {
  return id_0(x0_);
}

template <typename T1, typename T2>
T2 CategoryOps::cat(const std::type_identity_t<Cat<T1, T2>> &cat0,
                    const T1 &x0_, const T1 &x1_, const T1 &x2_, const T2 &x3_,
                    const T2 &x4_) {
  return cat0(x0_, x1_, x2_, x3_, x4_);
}

template <typename T1, typename T2, typename F0>
T2 CategoryOps::case_(F0 &&, const std::type_identity_t<Case<T1, T2>> &case0,
                      const T1 &x0_, const T1 &x1_, const T1 &x2_,
                      const T2 &x3_, const T2 &x4_) {
  return case0(x0_, x1_, x2_, x3_, x4_);
}

template <typename T1, typename T2, typename F0>
T2 CategoryOps::inl_(F0 &&, const std::type_identity_t<Inl<T1, T2>> &inl0,
                     const T1 &x0_, const T1 &x1_) {
  return inl0(x0_, x1_);
}

template <typename T1, typename T2, typename F0>
T2 CategoryOps::inr_(F0 &&, const std::type_identity_t<Inr<T1, T2>> &inr0,
                     const T1 &x0_, const T1 &x1_) {
  return inr0(x0_, x1_);
}

template <typename T1, typename T2>
T2 CategoryOps::resum(const T1 &, const T1 &, T2 reSum) {
  return reSum;
}

template <typename T1, typename T2>
ReSum<T1, T2>
CategoryOps::ReSum_id(const std::type_identity_t<Id_<T1, T2>> &x0_,
                      const T1 &x1_) {
  return CategoryOps::template id_<T1, T2>(x0_, x1_);
}

template <typename T1, typename T2, typename F0>
  requires std::is_invocable_r_v<T1, F0 &, const T1 &, const T1 &>
ReSum<T1, T2>
CategoryOps::ReSum_inl(F0 &&bif, const std::type_identity_t<Cat<T1, T2>> &h0,
                       const std::type_identity_t<Inl<T1, T2>> &h2, const T1 &a,
                       const T1 &b, const T1 &c, T2 h4) {
  return CategoryOps::template cat<T1, T2>(
      h0, a, b, bif(b, c),
      CategoryOps::template resum<T1, T2>(a, b, std::move(h4)),
      CategoryOps::template inl_<T1, T2>(bif, h2, b, c));
}

template <typename T1, typename T2, typename F0>
  requires std::is_invocable_r_v<T1, F0 &, const T1 &, const T1 &>
ReSum<T1, T2>
CategoryOps::ReSum_inr(F0 &&bif, const std::type_identity_t<Cat<T1, T2>> &h0,
                       const std::type_identity_t<Inr<T1, T2>> &h3, const T1 &a,
                       const T1 &b, const T1 &c, T2 h4) {
  return CategoryOps::template cat<T1, T2>(
      h0, a, b, bif(c, b),
      CategoryOps::template resum<T1, T2>(a, b, std::move(h4)),
      CategoryOps::template inr_<T1, T2>(bif, h3, c, b));
}

template <typename T1, typename T2, typename T4, typename F0, typename F1>
std::invoke_result_t<F0 &, std::type_identity<T4>, crane::rebind_t<T1, T4> &>
Function::case_sum1(F0 &&f, F1 &&g, const Sum1<T1, T2, T4> &ab) {
  if (std::holds_alternative<typename Sum1<T1, T2, T4>::Inl1>(ab.v())) {
    const auto &[a0] = std::get<typename Sum1<T1, T2, T4>::Inl1>(ab.v());
    return f(std::type_identity<T4>{}, a0);
  } else {
    const auto &[a0] = std::get<typename Sum1<T1, T2, T4>::Inr1>(ab.v());
    return g(std::type_identity<T4>{}, a0);
  }
}

template <typename T1, typename T2, typename T3>
crane::rebind_t<T2, T3>
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h0,
                   crane::rebind_t<T1, T3> x) {
  return crane_any_cast<crane::rebind_t<T2, T3>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h0))(std::move(x)));
}

template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1, typename T3,
          typename F0>
typename _tcI0::template M<T3> Interp::interp(F0 &&h0,
                                              const Itree<T1, T3> &x0_) {
  return _tcI0::template iter<T3, Itree<T1, T3>>(
      [=](const Itree<T1,
                      T3> &t)
          -> typename _tcI0::template M<Sum<Itree<T1, T3>, T3>> {
        auto &&_sv = t.observe();
        if (std::holds_alternative<typename ItreeF<T1, T3,
                                                   Itree<T1, T3>>::RetF>(
                _sv.v())) {
          const auto &[r0] =
              std::get<typename ItreeF<T1, T3, Itree<T1, T3>>::RetF>(_sv.v());
          return _tcI1::template ret<Sum<Itree<T1, T3>, T3>>(
              Sum<Itree<T1, T3>, T3>::inr(r0));
        } else if (std::holds_alternative<
                       typename ItreeF<T1, T3, Itree<T1, T3>>::TauF>(_sv.v())) {
          const auto &[t1] =
              std::get<typename ItreeF<T1, T3, Itree<T1, T3>>::TauF>(_sv.v());
          return _tcI1::template ret<Sum<Itree<T1, T3>, T3>>(
              Sum<Itree<T1, T3>, T3>::inl(t1));
        } else {
          const auto &[x, e0] =
              std::get<typename ItreeF<T1, T3, Itree<T1, T3>>::VisF>(_sv.v());
          return _tcI2::template fmap<crane::obj, Sum<Itree<T1, T3>, T3>>(
              [=, e0 = e0](const auto &x0) {
                return Sum<Itree<T1, T3>, T3>::inl(e0(x0));
              },
              h0(std::type_identity<crane::obj>{}, x));
        }
      },
      x0_);
}

template <MonadIter _tcI0, Monad _tcI1, Functor _tcI2, typename T1, typename T3,
          typename T4, typename F0>
Monads::template stateT<T3, _tcI0::template M, T4>
State::interp_state(F0 &&h0, Itree<T1, T4> x) {
  return [=](const T3 &x0) {
    return crane_any_cast<typename _tcI0::template M<std::pair<T3, T4>>>(
        Interp::template interp<MonadIter_stateT0<_tcI1, _tcI0, T3>,
                                Monads::template Monad_stateT<_tcI1, T3>,
                                Monads::template Functor_stateT<_tcI2, T3>, T1,
                                T4>(h0, x)(x0));
  };
}
