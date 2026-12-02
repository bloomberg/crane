#include "projection_result_overapplied.h"

uint64_t ProjectionResultOverapplied::getf(
    const std::pair<crane::fn<uint64_t(uint64_t, uint64_t)>, uint64_t> &a,
    uint64_t b, uint64_t p) {
  return a.first(b, p);
}

uint64_t ProjectionResultOverapplied::apply_snd(
    const std::pair<uint64_t, crane::fn<uint64_t(uint64_t, uint64_t)>> &p) {
  return p.second(p.first, UINT64_C(10));
}
