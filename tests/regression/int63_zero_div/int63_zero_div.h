#pragma once
/// @file
/// The `PrimInt63` division, modulo and shift mappings in `Mapping/Std` guard
/// their arguments with the wrong fallback: Rocq specifies `x mod 0 = x` and
/// `x / 0 = 0`, and a shift count of at least 63 gives 0.  The generated
/// templates return 0 for the modulo case, so the extracted program silently
/// disagrees with Rocq.

#include <cstdint>

struct Int63ZeroDiv {
  static inline const int64_t d = (true ? 0 : INT64_C(7) / (INT64_C(0) | true));
  static inline const int64_t m =
      (true ? INT64_C(7) : INT64_C(7) % (INT64_C(0) | true));
  static inline const int64_t s = 0;
  static inline const int64_t run =
      static_cast<int64_t>(
          (static_cast<uint64_t>(static_cast<int64_t>(
               (static_cast<uint64_t>(d) + static_cast<uint64_t>(m)) &
               UINT64_C(9223372036854775807))) +
           static_cast<uint64_t>(s)) &
          UINT64_C(9223372036854775807));
};
