#pragma once
/// @file
/// An action's answer has a type computed by a match, `ty b`. Bound at
/// `ty true`, the answer is a `nat`, and the box it comes in is opened there.
/// Found by cranefuzz round 59 (hand probe). Expected: `t` prints nothing and
/// answers 5.

#include "obj.h"
#include <cstdint>

struct ActionAnsweringTypeFamilyBound {
  using ty = crane::obj;
  static ty ask(bool b);
  static uint64_t t();
};
