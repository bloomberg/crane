#include "pure_op_hidden_effect.h"

int64_t PureOpHiddenEffect::let_arg(int64_t n) {
  [&]() {
    int64_t m = probe_tick(n);
    return static_cast<int64_t>(
        (static_cast<uint64_t>(m) + static_cast<uint64_t>(m)) &
        UINT64_C(9223372036854775807));
  }();
  return n;
}

int64_t PureOpHiddenEffect::match_arg(bool b, int64_t n) {
  (b
       ? probe_tick(n)
       : probe_tick(static_cast<int64_t>((static_cast<uint64_t>(n) + 1) &
                                         UINT64_C(9223372036854775807))));
  return n;
}

int64_t PureOpHiddenEffect::direct_arg(int64_t n) {
  probe_tick(n);
  return n;
}

uint64_t PureOpHiddenEffect::repeated_divisor(uint64_t n, uint64_t d) {
  uint64_t tick_nat1 = probe_tick_nat(n);
  uint64_t tick_nat2 = probe_tick_nat(d);
  return tick_nat2 != 0 ? tick_nat1 % tick_nat2 : tick_nat1;
}

uint64_t PureOpHiddenEffect::discarded_numerator(uint64_t n) {
  probe_tick_nat(n);
  return 0;
}

uint64_t PureOpHiddenEffect::branch_local(bool b, uint64_t n, uint64_t d) {
  if (b) {
    uint64_t tick_nat1 = probe_tick_nat(n);
    uint64_t tick_nat2 = probe_tick_nat(d);
    return tick_nat2 != 0 ? tick_nat1 % tick_nat2 : tick_nat1;
  }
  return probe_tick_nat(n);
}
