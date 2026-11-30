#include "functor_param_ctor_field.h"

uint64_t FunctorParamCtorField::made_depth(bool b) {
  return NamesImpl::depth(NamesImpl::mk(b));
}
