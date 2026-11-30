#pragma once
/// @file
/// Regression test: eponymous records with lowercase module names generate
/// inconsistent C++ naming. The struct definition uses the original casing
/// (e.g. `state`) but type references use <tt>String\.capitalize_ascii</tt>
/// (e.g. `State`), causing compilation failures.

#include <cstdint>

struct LowercaseEponymousRecord {
  struct state {
    uint64_t x;
    uint64_t y;

    state set_x(uint64_t n) const { return state{n, this->y}; }
  };

  static inline const state example =
      state{UINT64_C(0), UINT64_C(0)}.set_x(UINT64_C(42));
};
