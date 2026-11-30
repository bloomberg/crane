#include "cofix_unused_param_as_value.h"

CofixUnusedParamAsValue::stream CofixUnusedParamAsValue::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename CofixUnusedParamAsValue::stream::SCons {
        return {n, sconst(n)};
      });
}

CofixUnusedParamAsValue::stream CofixUnusedParamAsValue::c1(uint64_t) {
  return sconst(UINT64_C(0));
}

CofixUnusedParamAsValue::stream CofixUnusedParamAsValue::c4(uint64_t _x) {
  return c1(_x);
}
