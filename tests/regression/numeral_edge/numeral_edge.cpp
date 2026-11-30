#include "numeral_edge.h"

/// 6. Numeral as function argument
uint64_t NumeralEdge::take_nat(uint64_t n) { return n + 1; }

/// 10. Numeral in match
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

/// 11. Comparison with numeral
bool NumeralEdge::is_big(uint64_t n) { return 100 <= n; }
