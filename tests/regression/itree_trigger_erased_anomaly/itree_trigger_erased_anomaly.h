#pragma once
/// @file
/// An event is performed by the ITree library's `trigger` instead of `embed`,
/// which the effects library uses; and the recursive call of a `rec` is written
/// `trigger (Call k)` instead of `call k`. Found by cranefuzz round 59 (hand
/// probe). Expected: `t` prints "a" and a newline and answers 1, `t_rec` prints
/// nothing and answers 4.

#include <crane_fn.h>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <system_error>

struct ItreeTriggerErasedAnomaly {
  static uint64_t t();
  static uint64_t count(uint64_t n);
  static uint64_t t_rec();
};
