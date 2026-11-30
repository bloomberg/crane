#pragma once
/// @file

#include <cstdint>

struct SetTestPinUpdate {
  struct state {
    uint64_t acc;
    bool test_pin;
  };

  static state set_test_pin(const state &s, bool v);
  static inline const uint64_t t = []() {
    state s_ = set_test_pin(state{UINT64_C(6), false}, true);
    return s_.acc + (s_.test_pin ? UINT64_C(1) : UINT64_C(0));
  }();
};
