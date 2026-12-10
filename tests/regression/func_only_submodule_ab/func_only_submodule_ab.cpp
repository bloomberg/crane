#include "func_only_submodule_ab.h"

uint64_t FuncOnlySubmoduleAb::Root::A::inc(uint64_t n) { return n + 1; }

uint64_t FuncOnlySubmoduleAb::Root::B::dec(uint64_t n) {
  return crane::saturating_sub(n, UINT64_C(1));
}
