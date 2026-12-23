#pragma once
/// @file
/// `ITree.cat`, `ITree.subst` and `ITree.forever` in the erased mode, where
/// they are sequences and a loop. Found by cranefuzz round 59 (hand probe).
/// Expected: `t` prints "a" and answers 8, `t_subst` prints "a" and answers 2.
/// `spin` never ends, and is not run.

#include <cstdint>
#include <iostream>
#include <utility>

struct ItreeCombinatorsWithoutName {
  static uint64_t t();
  static uint64_t t_subst();
  static void spin();
};
