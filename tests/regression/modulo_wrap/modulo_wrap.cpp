#include "modulo_wrap.h"

uint64_t ModuloWrap::addr12_of_nat(uint64_t n) { return n % 4096; }

uint64_t ModuloWrap::byte_of_nat(uint64_t n) { return n % 256; }

uint64_t ModuloWrap::nibble_of_nat(uint64_t n) { return n % 16; }

uint64_t Nat::pow(uint64_t n, uint64_t m) {
  if (m <= 0) {
    return 1;
  }
  uint64_t m0 = m - 1;
  return n * Nat::pow(n, m0);
}
