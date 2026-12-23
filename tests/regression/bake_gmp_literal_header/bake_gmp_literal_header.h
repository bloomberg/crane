#pragma once
/// @file
/// Under `Mapping.NatGMP`, `Crane Bake` of a `bool` computed from `nat`
/// numerals: the bake unit includes `<gmpxx.h>`, which the numerals in the
/// constant's body demand and its type does not. The bake's compiler is told
/// where GMP is by `Set Crane Bake Flags`: Homebrew's two prefixes, besides the
/// compiler's own search path. Found by cranefuzz (round 47, FZ_GMP mode, seed
/// 47002). Expected: extraction succeeds; `k = false`, `t = 2`.

#include <gmpxx.h>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_k_7c4629083fd6;

struct BakeGmpLiteralHeader {
  static inline const bool k =
      crane::bake::read<bool>(crane_baked_k_7c4629083fd6);
  static inline const mpz_class t = (k ? (1_mpz) : (2_mpz));
};
