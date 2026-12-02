#pragma once
/// @file
/// Test Rocq sections

#include <cstdint>

struct Sections {
  static uint64_t add_n(uint64_t n, uint64_t m);
  static uint64_t mul_n(uint64_t n, uint64_t m);
  static uint64_t add_five(uint64_t m);
  static uint64_t mul_three(uint64_t m);
  static uint64_t sum_ab(uint64_t n, uint64_t m);
  static uint64_t prod_ab(uint64_t n, uint64_t m);
  static uint64_t use_inner(uint64_t a);
  static inline const uint64_t final_use = use_inner(5);

  template <typename A> static A identity(A x) { return x; }

  template <typename A> static A const_(A x, const A &) { return x; }

  static inline const uint64_t test_add = add_five(2);
  static inline const uint64_t test_mul = mul_three(4);
  static inline const uint64_t test_nested = final_use;
  static inline const uint64_t test_id = identity<uint64_t>(UINT64_C(7));
  static inline const uint64_t test_const =
      const_<uint64_t>(UINT64_C(3), UINT64_C(9));
};
