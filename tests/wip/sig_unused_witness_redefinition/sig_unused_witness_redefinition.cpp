#include "sig_unused_witness_redefinition.h"

uint64_t SigUnusedWitnessRedefinition::f(uint64_t h) {
  // Precondition: True
  uint64_t a;
  const uint64_t &_x = h;
  const uint64_t &_x0 = h;
  a = 3;
  uint64_t b;
  const uint64_t &_x0 = h;
  b = 4;
  return a + b;
}
