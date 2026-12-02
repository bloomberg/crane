#pragma once
/// @file
/// Ephyra round 40: a tail-recursive loop's accumulator, initialised from the
/// parameter `x`, is read only by a nested loop's argument that a chain of dead
/// temporaries makes dead (`b`, the unused reference `r`). Dead_stores, which
/// drops what a dropped store leaves unread round by round, stopped after a
/// fixed few rounds: the parameter, unread, was written without its name, and
/// the store `x = 0;` the loop makes on its tail call stayed (clang: use of
/// undeclared identifier 'x'; in other shapes: variable 'cur_acc' set but not
/// used). Fixed: it goes on while a round drops a store. Expected: `t = 0`.

#include <algorithm>
#include <cstdint>
#include <memory>

struct LoopVariableDeadStoreChain {
  static uint64_t g(uint64_t x, uint64_t y);
  static inline const uint64_t t = []() { return g(5, 7); }();
};
