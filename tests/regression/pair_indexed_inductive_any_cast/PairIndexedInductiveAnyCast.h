#pragma once
/// @file

#include "crane_fn.h"
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace PairIndexedInductiveAnyCast {
/// Type-indexed inductive where the constructor field is a pair. The type index
/// A is erased to `std::any`; accessing `fst`/`snd` of the pair field must emit
/// `std::any_cast<A>` in generated C++.
struct Pair_wrap {
  // DATA
  crane::obj a0;

  // ACCESSORS
  Pair_wrap clone() const { return {a0}; }

  // CREATORS
  static Pair_wrap mk_pair_wrap(crane::obj a0) { return {std::move(a0)}; }
};

struct Ops {
  template <typename A> static A get_fst(const Pair_wrap &p) {
    const auto &[pv] = p;
    return crane_any_cast<std::pair<A, Datatypes::Nat>>(pv).first;
  }

  template <typename A = void>
  static Datatypes::Nat get_snd(const Pair_wrap &p) {
    const auto &[pv] = p;
    return crane_any_cast<std::pair<A, Datatypes::Nat>>(pv).second;
  }

  template <typename A>
  static Pair_wrap make(const A &a, const Datatypes::Nat &n) {
    return Pair_wrap::mk_pair_wrap(std::make_pair(a, n));
  }
};
} // namespace PairIndexedInductiveAnyCast
