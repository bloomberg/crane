#pragma once
/// @file
/// Crane bug: under `Mapping.NatGMP`, `ST.new_array n x` writes its size as
/// `static_cast<std::size_t>(n)`, with `n` an `mpz_class`, which has no
/// conversion operator: "cannot convert 'mpz_class' to 'std::size_t' without a
/// conversion operator". The ST array operations assume `nat` is a machine
/// integer, which the documentation does not say (NatGMP is listed as an
/// independent choice of `nat`'s mapping); the index of
/// `ST.read_array`/`ST.write_array` is the same. Found by cranefuzz (round 46,
/// FZ_GMP FZ_ST mode, seed 46006). Expected: compiles; `t = 8`.

#include <cstddef>
#include <gmpxx.h>
#include <memory>
#include <span>
#include <utility>
#include <vector>

struct StArraySizeGmp {
  static inline const mpz_class t = []() -> mpz_class {
    std::shared_ptr<std::vector<std::pair<mpz_class, mpz_class>>> a =
        std::make_shared<std::vector<std::pair<mpz_class, mpz_class>>>(
            static_cast<std::size_t>((3_mpz)),
            std::make_pair((6_mpz), (2_mpz)));
    auto [x, y] = (*a)[(2_mpz)];
    return x + y;
  }();
};
