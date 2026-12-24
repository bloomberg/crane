#pragma once
/// @file
/// A local fixpoint returning a `nat` inside a branch of a `unit`-returning ST
/// function, reading the reference on each step. With the reference at 1,
/// `v2 p 2` writes `(5 * 2) mod 97 = 10`. Ephyra round 33.

#include <cstdint>
#include <memory>

struct StLocalFixReturn {
  static void v2(const std::shared_ptr<uint64_t> &p, uint64_t i);
};
