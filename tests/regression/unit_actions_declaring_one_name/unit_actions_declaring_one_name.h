#pragma once
/// @file
/// What answers `unit` is run as statements where it stands. Two in a row
/// declare variables of one name, by a `bind`, by taking a pair apart, or by a
/// `let`: each is a block of its own. Found by cranefuzz (FZ_ST, FZ_ARRAYS).
/// Expected: `two 1 2` prints "bd" and answers 1, `three (1, 0) (1, 1)` prints
/// "ad" and answers 1, `four 1 2` is 3.

#include <cstdint>
#include <iostream>
#include <utility>

struct UnitActionsDeclaringOneName {
  static uint64_t two(uint64_t a, uint64_t b);
  static uint64_t three(std::pair<uint64_t, uint64_t> p,
                        std::pair<uint64_t, uint64_t> q);
  static uint64_t four(uint64_t a, uint64_t b);
};
