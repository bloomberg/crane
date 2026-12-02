#include "sig_unused_witness_redefinition.h"

uint64_t SigUnusedWitnessRedefinition::f(uint64_t) {
  // Precondition: True
  uint64_t a;
  a = 3;
  uint64_t b;
  b = 4;
  return a + b;
}
