#include "existential_ctor_erased_fn.h"

uint64_t
ExistentialCtorErasedFn::read(const ExistentialCtorErasedFn::dynamic &d) {
  const auto &[x, f] = d;
  return f(x);
}
