#pragma once
/// @file

#include <cstdint>

struct PageAddress {
  static uint64_t addr12_of_nat(uint64_t n);
  static uint64_t page_of(uint64_t p);
  static uint64_t page_base(uint64_t p);
  static uint64_t branch_target(uint64_t pc, uint64_t off);
  static constexpr uint64_t p_small = 777;
  static constexpr uint64_t p_same = 600;
  static constexpr uint64_t p_cross_254 = 254;
  static constexpr uint64_t p_cross_255 = 255;
  static inline const uint64_t page_base_777 = page_base(UINT64_C(777));
  static inline const uint64_t branch_example =
      branch_target(UINT64_C(100), UINT64_C(42));
};
