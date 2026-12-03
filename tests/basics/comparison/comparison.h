#pragma once
/// @file
/// Test comparison type and operations.

#include <cstdint>
#include <utility>

struct Comparison {
  enum class Cmp { CMPLT, CMPEQ, CMPGT };

  template <typename P> static P cmp_rect(P cmpLt, P cmpEq, P cmpGt, Cmp c) {
    switch (c) {
    case Cmp::CMPLT: {
      return cmpLt;
    }
    case Cmp::CMPEQ: {
      return cmpEq;
    }
    case Cmp::CMPGT: {
      return cmpGt;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P cmp_rec(P cmpLt, P cmpEq, P cmpGt, Cmp c) {
    return cmp_rect<P>(std::move(cmpLt), std::move(cmpEq), std::move(cmpGt), c);
  }

  static uint64_t cmp_to_nat(Cmp c);
  static Cmp compare_nats(uint64_t a, uint64_t b);
  static uint64_t max_nat(uint64_t a, uint64_t b);
  static uint64_t min_nat(uint64_t a, uint64_t b);
  static uint64_t clamp(uint64_t val, uint64_t lo, uint64_t hi);
  static Cmp flip_cmp(Cmp c);
  static inline const uint64_t test_lt_nat = cmp_to_nat(Cmp::CMPLT);
  static inline const uint64_t test_eq_nat = cmp_to_nat(Cmp::CMPEQ);
  static inline const uint64_t test_gt_nat = cmp_to_nat(Cmp::CMPGT);
  static inline const Cmp test_compare_lt = compare_nats(3, 5);
  static inline const Cmp test_compare_eq = compare_nats(5, 5);
  static inline const Cmp test_compare_gt = compare_nats(7, 5);
  static inline const uint64_t test_max = max_nat(3, 7);
  static inline const uint64_t test_min = min_nat(3, 7);
  static inline const uint64_t test_clamp_lo = clamp(1, 3, 7);
  static inline const uint64_t test_clamp_mid = clamp(5, 3, 7);
  static inline const uint64_t test_clamp_hi = clamp(9, 3, 7);
  static inline const Cmp test_flip = flip_cmp(Cmp::CMPLT);
};
