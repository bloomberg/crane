#include "type_level_fun_apply.h"

TypeLevelFunApply::sem TypeLevelFunApply::app(
    const TypeLevelFunApply::ty &, const TypeLevelFunApply::ty &,
    const crane::fn<crane::obj(crane::obj)> &f, TypeLevelFunApply::sem x0_) {
  return crane_call_erased(f, std::move(x0_));
}
