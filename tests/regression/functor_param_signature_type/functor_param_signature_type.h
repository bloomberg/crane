#pragma once
/// @file
/// A call of a functor parameter's member is written against the member's
/// signature, and a cast of an argument to a parameter's type names the
/// type the signature spells: here <tt>D\.Defs\.TA\.t</tt>, an alias declared
/// in a
/// module of the parameter's signature that nothing in the unit declares or
/// otherwise names.  Its name was never planned, and printing the cast was
/// an anomaly ("names the unmapped global ... which resolving it did not
/// ask for"), as extracting ParseALot's LLPrediction was.

#include "crane_fn.h"
#include "obj.h"
#include <concepts>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A, typename P> struct SigT;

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

      static bool eq_dec(t x0_, t x1_) {
        return Ty::eqT(std::move(x0_), std::move(x1_));
      }
    };

    static bool t_eq_dec(typename TA::t x0_, typename TA::t x1_) {
      return TA::eq_dec(std::move(x0_), std::move(x1_));
    }
  };

  template <T D> struct UseFn {
    static bool same(const SigT<typename D::SymTy::terminal, crane::obj> &t0,
                     typename D::SymTy::terminal a) {
      const auto &[x, _] = t0;
      if (D::Defs::t_eq_dec(crane::any_cast<typename D::Defs::TA::t>(x),
                            std::move(a))) {
        return true;
      }
      return false;
    }
  };
};
