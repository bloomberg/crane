#include "st_array_of_list_shared_variant.h"

/// The sum of an array made from xs, and its elements read back.
std::pair<uint64_t, List<uint64_t>>
STArrayOfListSharedVariant::sum_of(const List<uint64_t> &xs) {
  std::vector<uint64_t> arr = crane::st::of_list<std::vector<uint64_t>>(xs);
  uint64_t a = arr[0];
  uint64_t b = arr[2];
  List<uint64_t> ys = crane::st::elems<List<uint64_t>>(arr);
  return std::make_pair(a + b, std::move(ys));
}
