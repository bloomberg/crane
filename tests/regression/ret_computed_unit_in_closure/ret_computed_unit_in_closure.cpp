#include "ret_computed_unit_in_closure.h"

uint64_t RetComputedUnitInClosure::in_each() {
  each(
      [](uint64_t n) -> std::monostate {
        if (Nat::even(n)) {
          return std::monostate{};
        }
        return std::monostate{};
      },
      List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())));
  return 1;
}

uint64_t RetComputedUnitInClosure::in_iter() {
  itree_iter(
      [](uint64_t k) -> Sum<uint64_t, std::monostate> {
        if (k == 0) {
          return Sum<uint64_t, std::monostate>::inr(std::monostate{});
        }
        uint64_t k0 = k - 1;
        if (Nat::even(k0)) {
        }
        return Sum<uint64_t, std::monostate>::inl(k0);
      },
      UINT64_C(2));
  return 2;
}

bool Nat::even(uint64_t n) {
  if (n == 0) {
    return true;
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    return false;
  }
  uint64_t n_ = n0 - 1;
  return even(n_);
}
