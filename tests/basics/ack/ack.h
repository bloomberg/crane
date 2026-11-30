#pragma once
/// @file

#include <cstdint>

struct Ack {
  static uint64_t ack(uint64_t m, uint64_t n);
};

struct Nat {
  static constexpr uint64_t one = 1;
};
