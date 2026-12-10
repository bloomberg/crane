// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#pragma once
#include <cstdint>
#include <vector>

inline int probe_ticks = 0;

inline int64_t probe_tick(int64_t x) {
  ++probe_ticks;
  return x;
}

inline std::vector<uint64_t> probe_nat_calls;

inline uint64_t probe_tick_nat(uint64_t x) {
  probe_nat_calls.push_back(x);
  return x;
}
