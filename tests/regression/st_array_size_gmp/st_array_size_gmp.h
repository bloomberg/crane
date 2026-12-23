#pragma once
/// @file
/// Under `Mapping.NatGMP`, the size `ST.new_array` takes and the index
/// `ST.read_array` takes are `mpz_class`es, which C++ does not convert to
/// integers: each is read as its `MachineInteger` says, or is a literal of
/// `std::size_t`. Next to `st_array_index_gmp`. Found by cranefuzz (round 46,
/// FZ_GMP FZ_ST mode, seed 46006). Expected: compiles; `t = 8`.

#include <gmpxx.h>
#include <memory>
#include <span>
#include <utility>
#include <vector>

struct StArraySizeGmp {
  static inline const mpz_class t = []() -> mpz_class {
    std::shared_ptr<std::vector<std::pair<mpz_class, mpz_class>>> a =
        std::make_shared<std::vector<std::pair<mpz_class, mpz_class>>>(
            3uz, std::make_pair((6_mpz), (2_mpz)));
    auto [x, y] = (*a)[2uz];
    return x + y;
  }();
};
