#include "boxed_result_alias_arrow.h"

BoxedResultAliasArrow::fn_of<BoxedResultAliasArrow::idx>
BoxedResultAliasArrow::pick(bool b) {
  return [=](uint64_t k) -> BoxedResultAliasArrow::idx {
    if (b) {
      return k + 1;
    }
    return k == 0;
  };
}
