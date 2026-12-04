#include "file_module_named_like_inductive.h"

reg FileModuleNamedLikeInductive::use(const Scalar &s) {
  return Scalar_Mod::load(s);
}

uint64_t Point::getx(const point &p) { return p.px; }

uint64_t Point::sum(uint64_t n0, uint64_t m0) { return n0 + m0; }

idx Cell_Mod::get(const Cell &c) {
  const auto &[n0] = c;
  return n0;
}

reg Scalar_Mod::load(const Scalar &s) {
  const auto &[n0] = s;
  return n0;
}
