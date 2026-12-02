#pragma once
/// @file
/// A call can write exactly as many type arguments as its callee has scheme
/// variables and still not write one per variable. `@pick_second P nat` writes
/// `P`, which has no variable, and `A`; the callee's variables are `A` and `B`.
/// Paired by list position, `nat` is handed to `B` -- the length agrees, so no
/// count check notices. Through the schema's binder map, `nat` goes to `A` and
/// `B` stays open for the later argument.

#include <cstdint>
#include <utility>

struct TyargEqualCountShift {
  template <typename A, typename B> static B pick_second(const A &, B b) {
    return b;
  }

  template <typename B> static B partial_pick(uint64_t a, B b) {
    return pick_second<uint64_t, B>(a, std::move(b));
  }

  static inline const bool chosen = partial_pick<bool>(3, true);
  static inline const uint64_t chosen_nat =
      partial_pick<uint64_t>(3, UINT64_C(9));
  static inline const bool full_pick =
      pick_second<uint64_t, bool>(UINT64_C(3), false);
};
