#pragma once
/// @file

#include <cstdint>
#include <utility>

struct Nat {
  static uint64_t pow(uint64_t n, uint64_t m);
};

struct ModuloWrap {
  static uint64_t addr12_of_nat(uint64_t n);
  static inline const uint64_t test_addr12_wrap =
      addr12_of_nat(Nat::pow(2, 12) + 5);
  static uint64_t byte_of_nat(uint64_t n);
  static inline const uint64_t test_byte_wrap = byte_of_nat(263);
  static uint64_t nibble_of_nat(uint64_t n);
  static inline const uint64_t test_nibble_wrap = nibble_of_nat(19);
  static inline const std::pair<std::pair<uint64_t, uint64_t>, uint64_t> t =
      std::make_pair(std::make_pair(test_addr12_wrap, test_byte_wrap),
                     test_nibble_wrap);
};
