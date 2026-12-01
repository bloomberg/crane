#include "type_level_fixpoint_arity.h"

TypeLevelFixpointArity::nfun TypeLevelFixpointArity::constN(uint64_t n,
                                                            uint64_t v) {
  if (n <= 0) {
    return v;
  }
  uint64_t k = n - 1;
  return crane_erase_fn([=](uint64_t) { return constN(k, v); });
}
