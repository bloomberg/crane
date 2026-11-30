#pragma once
/// @file
/// Regression harness for the Real floor guard (theories/cpp/crane_real.h).
/// The Rocq side only forces the generated header to include \<crane_real.h\>;
/// the actual checks (NaN / infinity / out-of-range doubles do not invoke
/// undefined behaviour when floored to int64_t) live in
/// real_floor_guard.t.cpp, which drives the shipped `r_floor_z` helper
/// directly.

#include <crane_real.h>

struct RealFloorGuard {
  static inline const Real anchor = Real(0.0L);
};
