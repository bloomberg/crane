#pragma once
/// @file
/// A local function takes an action and performs it twice: it takes it
/// suspended, as a top-level function does. Expected: `t` prints "xx".

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct LocalClosureActionParameter {
  static uint64_t t();
};
