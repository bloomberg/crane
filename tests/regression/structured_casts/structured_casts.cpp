#include "structured_casts.h"

int64_t StructuredCasts::f_wrap_u8(int64_t x) {
  return static_cast<int64_t>(static_cast<uint8_t>(x));
}

int64_t StructuredCasts::f_wrap_i8(int64_t x) {
  return static_cast<int64_t>(static_cast<int8_t>(x));
}

int64_t StructuredCasts::f_sat_u8(int64_t x) {
  return static_cast<int64_t>(crane::saturating_cast<uint8_t>(x));
}

int64_t StructuredCasts::f_sat_i8(int64_t x) {
  return static_cast<int64_t>(crane::saturating_cast<int8_t>(x));
}

bool StructuredCasts::f_is_size_max(int64_t x) {
  return static_cast<std::size_t>(x) == 18446744073709551615uz;
}

bool StructuredCasts::f_is_u64_max(uint64_t x) {
  return x == UINT64_C(18446744073709551615);
}

int64_t StructuredCasts::f_low_byte(uint64_t x) {
  return static_cast<int64_t>(static_cast<uint8_t>(x));
}

int64_t StructuredCasts::f_same(int64_t x) { return x; }
