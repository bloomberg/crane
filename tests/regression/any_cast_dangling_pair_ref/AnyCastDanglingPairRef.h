#pragma once
/// @file

#include "crane_fn.h"
#include <utility>

#include "Datatypes.h"

namespace AnyCastDanglingPairRef {
/// Reproduces TWO bugs in generated C++:
///
/// Bug A (dangling reference): Pattern-matching an erased pair generates const
/// std::any \&b = any_cast\<pair\<any,any\>\>(t).first; The temporary pair dies
/// at the semicolon; b dangles.
///
/// Bug B (no .first on std::any): "let tail := snd vs in fst tail" generates
/// auto tail = any_cast\<pair\<any,any\>\>(vs).second; // tail : std::any
/// Ty::sym_semty b = std::move(tail).first; // error: any has no .first Crane
/// should emit any_cast\<pair\<any,any\>\>(tail).first instead.
using tuple = crane::obj;
template <typename M>
concept SymTypes = requires {
  typename M::sym;
  typename M::sym_semty;
};

template <SymTypes Ty> struct Destruct {
  using symbols_semty = tuple;

  /// Bug A: match destructuring generates dangling const-ref bindings.
  static std::pair<crane::obj, crane::obj>
  swap_pair(typename Ty::sym, typename Ty::sym,
            const typename Datatypes::template List<typename Ty::sym> &,
            symbols_semty vs) {
    auto [a, t] =
        crane::any_cast<std::pair<crane::obj, crane::obj>>(std::move(vs));
    auto [b, _] =
        crane::any_cast<std::pair<crane::obj, crane::obj>>(std::move(t));
    return std::make_pair(crane::obj(std::move(b)), crane::obj(std::move(a)));
  }

  /// Bug B: let-chain through snd generates .first on std::any.
  static std::pair<crane::obj, crane::obj>
  use_both(typename Ty::sym, typename Ty::sym,
           const typename Datatypes::template List<typename Ty::sym> &,
           symbols_semty vs) {
    auto a = crane::any_cast<std::pair<crane::obj, crane::obj>>(vs).first;
    auto tail =
        crane::any_cast<std::pair<crane::obj, crane::obj>>(std::move(vs))
            .second;
    auto b =
        crane_any_cast<std::pair<crane::obj, crane::obj>>(std::move(tail))
            .first;
    return std::make_pair(crane::obj(std::move(a)), crane::obj(std::move(b)));
  }
};
} // namespace AnyCastDanglingPairRef
