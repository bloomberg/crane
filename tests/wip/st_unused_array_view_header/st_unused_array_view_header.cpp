#include "st_unused_array_view_header.h"

uint64_t StUnusedArrayViewHeader::g1(const uint64_t *p,
                                     std::span<const uint64_t>, uint64_t i) {
  uint64_t x = *p;
  return x + i;
}
