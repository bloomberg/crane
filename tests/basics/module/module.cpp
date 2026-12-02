#include "module.h"

Comparison NatOrdered::compare(uint64_t n, uint64_t m) {
  return n < m ? Comparison::LT : (m < n ? Comparison::GT : Comparison::EQ);
}
