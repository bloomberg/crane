#pragma once
/// @file
/// A call can write exactly as many type arguments as its callee has scheme
/// variables and still not write one per variable.  `@pick_second P nat`
/// writes `P`, which has no variable, and `A`; the callee's variables are
/// `A` and `B`.  Paired by list position, `nat` is handed to `B` -- the
/// length agrees, so no count check notices.  Through the schema's binder
/// map, `nat` goes to `A` and `B` stays open for the later argument.

#include <cstdint>
#include <utility>

struct TyargEqualCountShift {
  template <typename T1, typename T2> static T2 pick_second(const T1 &, T2 b) {
    return b;
  }

  template <typename T1> static T1 partial_pick(uint64_t x0_, T1 x1_) {
    return pick_second<uint64_t, T1>(x0_, std::move(x1_));
  }

  static inline const bool chosen = partial_pick<bool>(UINT64_C(3), true);
  static inline const uint64_t chosen_nat =
      partial_pick<uint64_t>(UINT64_C(3), UINT64_C(9));
  static inline const bool full_pick =
      pick_second<uint64_t, bool>(UINT64_C(3), false);
};
