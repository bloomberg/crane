#pragma once
/// @file
/// Crane bug: binding the fields of a record a call returns evaluated the
/// call once per field, so a function taking its own recursive result apart
/// into three fields made three recursive calls at every level --
/// `FMapAVL`'s `split` among them.  `count 40` made 3^40 calls.

#include <cstdint>
#include <utility>

struct RecordDestructureOnce {
  struct triple {
    uint64_t t_steps;
    uint64_t t_twice;
    uint64_t t_zero;
  };

  static triple count(uint64_t n);
  static inline const uint64_t r_steps = count(UINT64_C(40)).t_steps;
  static inline const uint64_t r_twice = count(UINT64_C(40)).t_twice;
  static inline const uint64_t r_zero = count(UINT64_C(40)).t_zero;
};
