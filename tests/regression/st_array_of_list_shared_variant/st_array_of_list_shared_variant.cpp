#include "st_array_of_list_shared_variant.h"

std::pair<uint64_t, List<uint64_t>>
STArrayOfListSharedVariant::sum_of(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = ST::array_of_list<uint64_t>(xs);
  uint64_t a = (*arr)[0];
  uint64_t b = (*arr)[2];
  return std::make_pair(a + b, ST::array_to_list<uint64_t>(*arr));
}
