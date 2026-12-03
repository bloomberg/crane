#include "dep_type_fn_any_cast.h"

DepTypeFnAnyCast::dt DepTypeFnAnyCast::mk(uint64_t n) {
  if (n == 0) {
    return UINT64_C(5);
  }
  return List<crane::obj>::of(
      {UINT64_C(1), UINT64_C(2), UINT64_C(3), UINT64_C(4)});
}

uint64_t DepTypeFnAnyCast::run(uint64_t k) {
  return crane::any_cast<uint64_t>(mk(0)) +
         List<uint64_t>(crane::any_cast<List<crane::obj>>(mk(1))).length() + k;
}
