#pragma once

#include <cstdint>
#include <probe_tick.h>

struct PureOpHiddenEffect {
  static int64_t let_arg(int64_t n);
  static int64_t match_arg(bool b, int64_t n);
  static int64_t direct_arg(int64_t n);
};
