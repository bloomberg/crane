#pragma once

#include "fn.h"
#include "shared_block.h"
#include <cstdint>
#include <utility>

struct IdOverAppliedLambdaArg {
  static uint64_t one_arg(uint64_t k);
  static uint64_t two_args(uint64_t k);
  static uint64_t control(uint64_t k);
};

struct Datatypes {
  template <typename T1> static T1 id(T1 x);
};

template <typename T1> T1 Datatypes::id(T1 x) { return x; }
