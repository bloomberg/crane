#pragma once
/// @file
/// A call of a functor parameter's member is written against the member's
/// signature, and a cast of an argument to a parameter's type names the type
/// the signature spells: here `D.Defs.TA.t`, an alias declared in a module of
/// the parameter's signature that nothing in the unit declares or otherwise
/// names. Its name was never planned, and printing the cast was an anomaly
/// ("names the unmapped global ... which resolving it did not ask for"), as
/// extracting ParseALot's LLPrediction was.

#include "crane_fn.h"
#include <concepts>
#include <stdexcept>
#include <utility>
#include <variant>

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator SigT<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const P &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

template <typename M>
concept SymbolTypes = requires {
  typename M::terminal;
  {
    M::eqT(std::declval<typename M::terminal>(),
           std::declval<typename M::terminal>())
  } -> std::same_as<bool>;
  typename M::semty;
};
template <typename M>
concept DefsT = requires {
  {
    M::t_eq_dec(std::declval<typename M::TA::t>(),
                std::declval<typename M::TA::t>())
  } -> std::same_as<bool>;
};
template <typename M>
concept T = requires {
  requires SymbolTypes<typename M::SymTy>;
};

struct FunctorParamSignatureType {
  template <SymbolTypes Ty> struct DefsFn {
    struct TA {
      using t = typename Ty::terminal;

      static bool eq_dec(t x, t x0) {
        return Ty::eqT(std::move(x), std::move(x0));
      }
    };

    static bool t_eq_dec(typename TA::t x, typename TA::t x0) {
      return TA::eq_dec(std::move(x), std::move(x0));
    }
  };

  template <T D> struct UseFn {
    static bool same(const SigT<typename D::SymTy::terminal, crane::obj> &t0,
                     typename D::SymTy::terminal a) {
      const auto &[a_, _] = t0;
      if (D::Defs::t_eq_dec(crane::any_cast<typename D::Defs::TA::t>(a_),
                            std::move(a))) {
        return true;
      }
      return false;
    }
  };
};
