#pragma once
/// @file
/// Crane bug (Ephyra round 33, pre-existing): a local fixpoint returning a
/// `nat` inside a branch of a `unit`-returning ST function.  Expected: the
/// lambda returns the fixpoint's value, `(acc5 * i) mod 97` after reading
/// the reference on each step.  Actual: its loop writes `return;` in a
/// lambda declared to return `uint64_t` (clang: non-void block should
/// return a value), and the reads are dropped.

#include <cstdint>
#include <memory>
#include <variant>

struct StLocalFixReturn {
  static void v2(std::shared_ptr<uint64_t> p, uint64_t i);
};
