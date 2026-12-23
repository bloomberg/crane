#pragma once
/// @file
/// A local function, named by a `let` and called twice, answers
/// `itree ioE nat`: it is typed by the answer, the event type `ioE` having no
/// C++ type. Next to `local_effect_function_specialization`, which answers
/// `unit`. Expected: `t` prints "xx" and answers 5.

#include "fn.h"
#include <cstdint>
#include <iostream>

struct LocalEffectFunctionTypeAnomaly {
  static uint64_t t();
};
