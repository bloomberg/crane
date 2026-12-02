#include "recursive_under_option.h"

RecursiveUnderOption::c RecursiveUnderOption::build(uint64_t n) {
  if (n == 0) {
    return c::n(std::optional<RecursiveUnderOption::c>());
  }
  uint64_t m = n - 1;
  return c::n(std::make_optional<RecursiveUnderOption::c>(build(m)));
}

uint64_t RecursiveUnderOption::depth(const RecursiveUnderOption::c &x) {
  const auto &[o] = std::get<RecursiveUnderOption::c::N>(x.v());
  if ((*o).has_value()) {
    const RecursiveUnderOption::c &y = **o;
    return depth(y) + 1;
  }
  return 0;
}
