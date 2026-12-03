#include "constraint_substitution_obj.h"

uint64_t
ConstraintSubstitutionObj::tree_obs(const ConstraintSubstitutionObj::tree &t) {
  if (std::holds_alternative<ConstraintSubstitutionObj::tree::Leaf>(t.v())) {
    return 1;
  }
  const auto &[l, v, r] =
      std::get<ConstraintSubstitutionObj::tree::Node>(t.v());
  auto add1 = tree_obs(*l) * 7 + v + tree_obs(*r) * 3;
  return add1 % UINT64_C(10007);
}

int64_t ConstraintSubstitutionObj::h2a(uint64_t) { return 0; }

Sum<ConstraintSubstitutionObj::st<uint64_t>,
    std::optional<ConstraintSubstitutionObj::tree>>
ConstraintSubstitutionObj::h2b(uint64_t n36) {
  return n36 == 0
      ? Sum<ConstraintSubstitutionObj::st<uint64_t>,
            std::optional<ConstraintSubstitutionObj::tree>>::inr(
            std::optional<ConstraintSubstitutionObj::tree>())
      : Sum<ConstraintSubstitutionObj::st<uint64_t>,
            std::optional<ConstraintSubstitutionObj::tree>>::inr(
            std::make_optional<ConstraintSubstitutionObj::tree>(tree::leaf()));
}
