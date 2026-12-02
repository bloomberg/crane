#include "sum.h"

uint64_t Sum::either_to_nat(const Sum::either<uint64_t, uint64_t> &e) {
  if (std::holds_alternative<Sum::either<uint64_t, uint64_t>::Left>(e.v())) {
    const auto &[n] = std::get<Sum::either<uint64_t, uint64_t>::Left>(e.v());
    return n;
  } else {
    const auto &[m] = std::get<Sum::either<uint64_t, uint64_t>::Right>(e.v());
    return m;
  }
}
