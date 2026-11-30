#pragma once

#include "small_vector.h"
#include <atomic>
#include <crane_itree.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

struct Nat {};

struct STFibonacci {
  static uint64_t fib_ST(uint64_t n);
  static uint64_t fib_fun(uint64_t n);
};
