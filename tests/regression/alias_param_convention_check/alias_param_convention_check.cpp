#include "alias_param_convention_check.h"

uint64_t AliasParamConventionCheck::op1(AliasParamConventionCheck::t1 p) {
  return std::move(p.first);
}
