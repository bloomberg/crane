#pragma once
/// @file
/// Crane bug: a record taken apart where an expression is expected -- here
/// a constructor's argument -- was generated as one declaration per field,
/// each evaluating the record's expression afresh, so a function taking its
/// own recursive result apart into three fields made three recursive calls
/// at every level.  `count 40` made 3^40 calls.  The statement form was
/// fixed before; see `record_destructure_once`.

#include <cstdint>
#include <utility>

struct RecordDestructureOnceExpr {
  struct triple {
    uint64_t t_steps;
    uint64_t t_twice;
    uint64_t t_zero;
  };

  static triple count(uint64_t n);
  static inline const uint64_t r_steps = count(UINT64_C(40)).t_steps;
};
