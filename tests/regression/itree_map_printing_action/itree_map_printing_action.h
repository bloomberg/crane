#pragma once
/// @file
/// `ITree.map` over an operation answering `unit`, written in place: the
/// operation is performed as a statement. Next to
/// tests/regression/itree_map_effect_operation. Found by cranefuzz round 59
/// (hand probe). Expected: `t` prints "b" and answers 3.

#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

struct ItreeMapPrintingAction {
  static uint64_t t();
};
