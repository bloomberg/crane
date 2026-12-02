#include "dependent_match_branch_types.h"

Nat DependentMatchBranchTypes::hd(const Nat &,
                                  const DependentMatchBranchTypes::vec &v) {
  if (std::holds_alternative<DependentMatchBranchTypes::vec::Vnil>(v.v())) {
    throw std::logic_error("unreachable: impossible dependent match branch");
  } else {
    const auto &[_, x, _] =
        std::get<DependentMatchBranchTypes::vec::Vcons>(v.v());
    return x;
  }
}
