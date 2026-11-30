#pragma once
/// @file
/// Regression for the DequeList `map`/`flat_map`/`concat` mappings: their
/// result element type is inferred from the deque's `value_type`, never from
/// <tt>\%aN\.front()</tt>, so the operations are total on the empty deque
/// (calling
/// `front()` on an empty deque would be undefined behaviour). Each operation is
/// wrapped in a function so it is exercised at runtime on both empty and
/// non-empty inputs supplied by the test driver (CWE-476 / CWE-125).

#include <cstdint>
#include <deque>
#include <type_traits>
#include <utility>

struct DequeEmptyOps {
  static uint64_t double_(uint64_t n);
  static std::deque<uint64_t> dup(uint64_t n);
  static std::deque<uint64_t> run_map(const std::deque<uint64_t> &l);
  static std::deque<uint64_t> run_flatmap(const std::deque<uint64_t> &l);
  static std::deque<uint64_t>
  run_concat(const std::deque<std::deque<uint64_t>> &x0_);
};
