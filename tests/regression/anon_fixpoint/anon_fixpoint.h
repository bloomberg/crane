#pragma once
/// @file
/// Test anonymous/local fixpoints

#include <cstdint>

struct AnonFixpoint {
  static uint64_t sum_to(uint64_t n);
  static uint64_t factorial(uint64_t m);
  static uint64_t double_sum(uint64_t m);
  static uint64_t gcd(uint64_t a, uint64_t b);
  static uint64_t test_shadow(uint64_t n);
  static inline const uint64_t test_sum_5 = sum_to(5);
  static inline const uint64_t test_sum_0 = sum_to(0);
  static inline const uint64_t test_fact_5 = factorial(5);
  static inline const uint64_t test_fact_0 = factorial(0);
  static inline const uint64_t test_double = double_sum(3);
  static inline const uint64_t test_gcd = gcd(12, 6);
};
