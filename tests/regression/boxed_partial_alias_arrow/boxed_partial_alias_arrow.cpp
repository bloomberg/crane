#include "boxed_partial_alias_arrow.h"

BoxedPartialAliasArrow::fn_of<BoxedPartialAliasArrow::idx>
BoxedPartialAliasArrow::pick(bool b) {
  return [=](uint64_t k) -> BoxedPartialAliasArrow::idx {
    if (b) {
      return k + UINT64_C(1);
    } else {
      return k == UINT64_C(0);
    }
  };
}

uint64_t BoxedPartialAliasArrow::partial(uint64_t x0_) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pick_1 = crane::immortal(pick(true));
  return crane::any_cast<uint64_t>(pick_1(x0_));
}

bool BoxedPartialAliasArrow::partial_flag(uint64_t x0_) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pick_1 = crane::immortal(pick(false));
  return crane::any_cast<bool>(pick_1(x0_));
}
