#pragma once
/// @file

#include "saturating.h"
#include <cstddef>
#include <cstdint>
#include <numeric>

struct StructuredCasts {
  static int64_t f_wrap_u8(int64_t x);
  static int64_t f_wrap_i8(int64_t x);
  static int64_t f_sat_u8(int64_t x);
  static int64_t f_sat_i8(int64_t x);
  static bool f_is_size_max(int64_t x);
  static bool f_is_u64_max(uint64_t x);
  static int64_t f_low_byte(uint64_t x);
  static int64_t f_same(int64_t x);
  static inline const int64_t wrap_u8_m1 = 255;
  static inline const int64_t wrap_u8_255 = 255;
  static inline const int64_t wrap_u8_256 = 0;
  static inline const int64_t wrap_i8_m1 = -1;
  static inline const int64_t wrap_i8_128 = -128;
  static inline const int64_t wrap_i8_255 = -1;
  static inline const int64_t sat_u8_m1 = 0;
  static inline const int64_t sat_u8_256 = 255;
  static inline const int64_t sat_i8_m129 = -128;
  static inline const int64_t sat_i8_128 = 127;
  static inline const bool size_max_constant = true;
  static inline const int64_t low_byte_constant = 1;
  static inline const bool min_constant = true;
};
