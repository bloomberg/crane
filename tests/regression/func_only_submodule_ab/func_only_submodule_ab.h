#pragma once
/// @file

#include <cstdint>
#include <numeric>

struct FuncOnlySubmoduleAb {
  struct Root {
    struct A {
      static uint64_t inc(uint64_t n);
    };

    struct B {
      static uint64_t dec(uint64_t x0_);
    };
  };

  static inline const uint64_t t = Root::A::inc(Root::B::dec(UINT64_C(3)));
};
