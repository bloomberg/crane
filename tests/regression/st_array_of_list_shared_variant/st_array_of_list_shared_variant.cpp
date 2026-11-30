#include "st_array_of_list_shared_variant.h"

std::pair<uint64_t, List<uint64_t>>
STArrayOfListSharedVariant::sum_of(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = [&]() {
    if (crane::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
      return std::make_shared<std::vector<uint64_t>>();
    } else {
      const auto &[a0, a1] = crane::get<typename List<uint64_t>::Cons>(xs.v());
      std::shared_ptr<std::vector<uint64_t>> arr =
          std::make_shared<std::vector<uint64_t>>(
              static_cast<std::size_t>(a1->length_onto(UINT64_C(1))), a0);
      ST::template write_from<uint64_t, uint64_t>(*arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  uint64_t a = std::as_const(*arr)[0];
  uint64_t b = std::as_const(*arr)[2];
  return std::make_pair(a + b, ST::template array_to_list<uint64_t, uint64_t>(
                                   std::as_const(*arr)));
}
