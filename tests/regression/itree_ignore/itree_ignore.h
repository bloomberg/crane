#pragma once
/// @file
/// `ITree.ignore` in an erased `itree` performs its action and drops the
/// answer. Expected: `t` prints "x" and answers 2.

#include <cstdint>
#include <iostream>

struct ItreeIgnore {
  static uint64_t t();
};
