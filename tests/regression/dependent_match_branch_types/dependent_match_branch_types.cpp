#include "dependent_match_branch_types.h"

Nat DependentMatchBranchTypes::hd(const Nat &,
                                  const DependentMatchBranchTypes::vec &v) {
  if (std::holds_alternative<typename DependentMatchBranchTypes::vec::Vnil>(
          v.v())) {
    throw std::logic_error("unreachable: impossible dependent match branch");
  } else {
    const auto &[_, a1, _] =
        std::get<typename DependentMatchBranchTypes::vec::Vcons>(v.v());
    return a1;
  }
}
