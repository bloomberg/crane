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
       : probe_tick(
             static_cast<int64_t>((static_cast<uint64_t>(n) + UINT64_C(1)) &
                                  UINT64_C(9223372036854775807))));
  return n;
}

int64_t PureOpHiddenEffect::direct_arg(int64_t n) {
  probe_tick(n);
  return n;
}
