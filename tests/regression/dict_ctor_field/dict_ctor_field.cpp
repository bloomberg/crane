#include "dict_ctor_field.h"

uint64_t DictCtorField::run(const DictCtorField::box &b) {
  const auto &[a0, a1] = b;
  return a0.sz(a1);
}
