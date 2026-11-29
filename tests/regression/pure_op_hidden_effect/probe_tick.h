// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#pragma once
#include <cstdint>

inline int probe_ticks = 0;

inline int64_t probe_tick(int64_t x) {
  ++probe_ticks;
  return x;
}
