#include "module_alias_shadows_global.h"

uint64_t dbl(uint64_t n) { return n + n; }

uint64_t ModuleAliasShadowsGlobal::R::dbl(uint64_t x0_) { return ::dbl(x0_); }

uint64_t ModuleAliasShadowsGlobal::dbl(uint64_t x0_) { return ::dbl(x0_); }

bool ModuleAliasShadowsGlobal::even(uint64_t x0_) { return Nat::even(x0_); }

uint64_t ModuleAliasShadowsGlobal::Q::dbl(uint64_t n) {
  return ModuleAliasShadowsGlobal::dbl(ModuleAliasShadowsGlobal::dbl(n));
}

bool Nat::even(uint64_t n) {
  if (n <= 0) {
    return true;
  }
  uint64_t n0 = n - 1;
  if (n0 <= 0) {
    return false;
  }
  uint64_t n_ = n0 - 1;
  return Nat::even(n_);
}
