#pragma once
/// @file
/// An action that is a polymorphic function over-applied through a type
/// abbreviation: `sret 1 3`, where `sret : A -> st A` and
/// `st A := nat -> itree ioE (A * nat)`. The type of the call is read through
/// the abbreviation at the instantiated `A`, so the bound pair is `nat * nat`,
/// not one at `sret`'s own type variable, and the binder check under
/// `CRANE_CHECK_IR` accepts it. `t` prints nothing and answers 4.

#include "fn.h"
#include <cstdint>
#include <utility>

struct EffectStateAbbreviationBinderIr {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A x) {
    return [=, x = std::move(x)](uint64_t s) { return std::make_pair(x, s); };
  }

  static uint64_t t();
};
