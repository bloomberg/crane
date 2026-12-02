#include "dict_ctor_field.h"

uint64_t DictCtorField::run(const DictCtorField::box &b) {
  const auto &[d, n] = b;
  return d.sz(n);
}
