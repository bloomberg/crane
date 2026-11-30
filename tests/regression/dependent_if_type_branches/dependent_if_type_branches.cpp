#include "dependent_if_type_branches.h"

crane::obj DependentIfTypeBranches::choose(uint64_t n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto erased_fn =
      crane::immortal(crane_erase_fn([](uint64_t k) { return k + 1; }));
  if (n == 0) {
    return UINT64_C(7);
  }
  return erased_fn;
}
