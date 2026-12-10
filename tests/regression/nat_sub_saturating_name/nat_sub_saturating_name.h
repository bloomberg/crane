#pragma once
/// @file
/// A `nat` subtraction was extracted as `std::sub_sat`, the
/// saturation-arithmetic name of the C++26 working draft. The final C++26 text
/// renamed it `std::saturating_sub` (`__cpp_lib_saturation_arithmetic`
/// 202603L), and libc++ 23 declares only the new name, so the code did not
/// compile there. It is now `crane::saturating_sub` (saturating.h), which calls
/// whichever name the library declares; likewise the other saturating operators
/// and `crane::saturating_cast`. Expected: `monus 7 3 = 4`, `monus 3 7 = 0`,
/// with either library.

#include "saturating.h"
#include <cstdint>
#include <numeric>

struct NatSubSaturatingName {
  static uint64_t monus(uint64_t n, uint64_t m);
};
