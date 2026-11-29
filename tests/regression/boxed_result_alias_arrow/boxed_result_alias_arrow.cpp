#include "boxed_result_alias_arrow.h"

BoxedResultAliasArrow::fn_of<BoxedResultAliasArrow::idx>
BoxedResultAliasArrow::pick(bool b) {
  return [=](uint64_t k) -> BoxedResultAliasArrow::idx {
    if (b) {
      return k + UINT64_C(1);
    } else {
      return k == UINT64_C(0);
    }
  };
}
