#include "mutual_recursion.h"

bool MutualRecursion::is_even(uint64_t n) {
  if (n == 0) {
    return true;
  }
  uint64_t m = n - 1;
  return is_odd(m);
}

bool MutualRecursion::is_odd(uint64_t n) {
  if (n == 0) {
    return false;
  }
  uint64_t m = n - 1;
  return is_even(m);
}

uint64_t MutualRecursion::tree_sum(const MutualRecursion::tree<uint64_t> &t) {
  if (std::holds_alternative<MutualRecursion::tree<uint64_t>::Leaf>(t.v())) {
    const auto &[n] = std::get<MutualRecursion::tree<uint64_t>::Leaf>(t.v());
    return n;
  } else {
    const auto &[f] = std::get<MutualRecursion::tree<uint64_t>::Node>(t.v());
    return forest_sum(*f);
  }
}

uint64_t
MutualRecursion::forest_sum(const MutualRecursion::forest<uint64_t> &f) {
  if (std::holds_alternative<MutualRecursion::forest<uint64_t>::Empty>(f.v())) {
    return 0;
  } else {
    const auto &[t, rest] =
        std::get<MutualRecursion::forest<uint64_t>::Trees>(f.v());
    return tree_sum(*t) + forest_sum(*rest);
  }
}
