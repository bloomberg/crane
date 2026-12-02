#include "signature_parity_fix.h"

uint64_t SignatureParityFix::f(uint64_t seed) {
  uint64_t n = seed + 1;
  // Tail recursion as a loop.
  uint64_t cur_n = n;
  while (cur_n != 0) {
    --cur_n;
  }
  return seed;
}
