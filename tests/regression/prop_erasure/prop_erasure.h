#pragma once
/// @file
/// Test that Prop terms are erased during extraction.

#include <cstdint>

struct PropErasure {
  static uint64_t with_proof_arg(uint64_t n);
  static inline const uint64_t use_proof = with_proof_arg(5);
  static constexpr uint64_t simple_value = 7;
  static uint64_t add_with_proof(uint64_t n, uint64_t m);
  static inline const uint64_t test_add_proof = add_with_proof(3, 4);
  static inline const uint64_t test_use_proof = use_proof;
  static inline const uint64_t test_simple = simple_value;
};
