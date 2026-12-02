#include "guard_compare_mapped_result.h"

bool GuardCompareMappedResult::eqt(const GuardCompareMappedResult::tree &a,
                                   const GuardCompareMappedResult::tree &b) {
  if (&b == &a) {
    return true;
  }
  if (std::holds_alternative<GuardCompareMappedResult::tree::Leaf>(a.v())) {
    if (std::holds_alternative<GuardCompareMappedResult::tree::Leaf>(b.v())) {
      return true;
    } else {
      return false;
    }
  } else {
    const auto &[l, x, r] =
        std::get<GuardCompareMappedResult::tree::Node>(a.v());
    if (std::holds_alternative<GuardCompareMappedResult::tree::Leaf>(b.v())) {
      return false;
    } else {
      const auto &[l_, x_, r_] =
          std::get<GuardCompareMappedResult::tree::Node>(b.v());
      return eqt(*l, *l_) && x == x_ && eqt(*r, *r_);
    }
  }
}
