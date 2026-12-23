#include "itree_iter_of_the_category.h"

uint64_t ItreeIterOfTheCategory::t() {
  return itree_iter(
      [](uint64_t n) -> Sum<uint64_t, uint64_t> {
        if (n == 0) {
          return Sum<uint64_t, uint64_t>::inr(4);
        }
        uint64_t k = n - 1;
        std::cout << "a";
        return Sum<uint64_t, uint64_t>::inl(k);
      },
      UINT64_C(3));
}
