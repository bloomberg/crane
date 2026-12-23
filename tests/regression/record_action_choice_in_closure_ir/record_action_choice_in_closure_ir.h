#pragma once
/// @file
/// Crane bug: under `CRANE_CHECK_IR=1` extraction stops in the typed fit check:
/// a closure put in a slot of a function type (destination, unrelated). In a
/// local function called twice, an action is chosen by a polymorphic `pick`,
/// stored in a record and projected out again. Without the record, or without
/// the local function, the check accepts. The C++ is right with the check off.
/// Found by cranefuzz round 58 (FZ_EFFX). Expected: extracts; `t` prints "aa"
/// and answers 1.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct RecordActionChoiceInClosureIr {
  struct job {
    crane::fn<void(std::monostate)> act;
    uint64_t other;
  };

  template <typename A> static A pick(bool c, A x, A y) {
    if (c) {
      return x;
    }
    return y;
  }

  static uint64_t t();
};
