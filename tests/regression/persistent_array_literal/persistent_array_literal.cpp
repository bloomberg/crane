#include "persistent_array_literal.h"

uint64_t PersistentArrayLiteral::inline_get(int64_t i) {
  return persistent_array<uint64_t>(
      {UINT64_C(2), UINT64_C(7), UINT64_C(1), UINT64_C(8)}, UINT64_C(0))
      .get(i);
}

persistent_array<uint64_t> PersistentArrayLiteral::pick(bool b) {
  if (b) {
    return persistent_array<uint64_t>({UINT64_C(1), UINT64_C(2)}, UINT64_C(0));
  }
  return persistent_array<uint64_t>({UINT64_C(5), UINT64_C(6), UINT64_C(7)},
                                    UINT64_C(4));
}
