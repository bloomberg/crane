#include "sibling_module_type_qualified.h"

uint64_t SiblingModuleTypeQualified::f(const Lib::t &x) {
  const auto &[n] = x;
  return n;
}

uint64_t SiblingModuleTypeQualified::g(const Lib::Inner::u &y) {
  const auto &[n] = y;
  return n;
}
