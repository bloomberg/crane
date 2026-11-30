#include "numeral_edge.h"

uint64_t NumeralEdge::take_nat(uint64_t n) { return n + 1; }

uint64_t NumeralEdge::classify(uint64_t n) {
  if (n <= 0) {
    return 0;
  }
  uint64_t n0 = n - 1;
  if (n0 <= 0) {
    return 1;
  }
  return 2;
}

bool NumeralEdge::is_big(uint64_t n) { return 100 <= n; }
