#include "persistent_array_set_in_place.h"

persistent_array<uint64_t>
PersistentArraySetInPlace::fill_row(uint64_t count, int64_t i,
                                    persistent_array<uint64_t> a) {
  if (count == 0) {
    return a;
  }
  uint64_t k = count - 1;
  return fill_row(k, static_cast<int64_t>((static_cast<uint64_t>(i) + 1) &
                                          UINT64_C(9223372036854775807)),
                  std::move(a).set(i, count % 10));
}

persistent_array<uint64_t>
PersistentArraySetInPlace::fill(uint64_t rows, uint64_t width, int64_t row,
                                persistent_array<uint64_t> a) {
  if (rows == 0) {
    return a;
  }
  uint64_t r = rows - 1;
  return fill(
      r, width, static_cast<int64_t>((static_cast<uint64_t>(row) + 1) &
                                     UINT64_C(9223372036854775807)),
      fill_row(width, static_cast<int64_t>((static_cast<uint64_t>(row) * 1000) &
                                           UINT64_C(9223372036854775807)),
               std::move(a)));
}

persistent_array<uint64_t>
PersistentArraySetInPlace::by_fold(const List<int64_t> &l,
                                   persistent_array<uint64_t> a) {
  return l.template fold_left<persistent_array<uint64_t>>(
      [](persistent_array<uint64_t> acc, int64_t i) {
        return std::move(acc).set(i, UINT64_C(1));
      },
      std::move(a));
}
