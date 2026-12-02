#include "constraint_substitution_obj.h"

uint64_t
ConstraintSubstitutionObj::tree_obs(const ConstraintSubstitutionObj::tree &t) {
  if (std::holds_alternative<ConstraintSubstitutionObj::tree::Leaf>(t.v())) {
    return 1;
  } else {
    const auto &[l, v, r] =
        std::get<ConstraintSubstitutionObj::tree::Node>(t.v());
    auto _once1 = tree_obs(*l) * 7 + v + tree_obs(*r) * 3;
    return _once1 % UINT64_C(10007);
  }
}

int64_t ConstraintSubstitutionObj::h2a(uint64_t) { return 0; }

Sum<ConstraintSubstitutionObj::st<uint64_t>,
    std::optional<ConstraintSubstitutionObj::tree>>
ConstraintSubstitutionObj::h2b(uint64_t n36) {
  if (n36 == 0) {
    if (List<uint64_t>::nil().template fold_left<bool>(
            [](bool acc37, uint64_t) { return mon_bool::mop(acc37, acc37); },
            true)) {
      return Sum<ConstraintSubstitutionObj::st<uint64_t>,
                 std::optional<ConstraintSubstitutionObj::tree>>::inr(
          std::optional<ConstraintSubstitutionObj::tree>());
    }

    const List<ConstraintSubstitutionObj::st<ConstraintSubstitutionObj::pt>> &l42 =
        List<uint64_t>::nil().template flat_map<
            ConstraintSubstitutionObj::st<ConstraintSubstitutionObj::pt>>([](
            uint64_t) {
          return List<
              ConstraintSubstitutionObj::st<ConstraintSubstitutionObj::pt>>::nil();
        });
    const Sum<ConstraintSubstitutionObj::st<uint64_t>,
              std::optional<ConstraintSubstitutionObj::tree>> &acc43 =
        Sum<ConstraintSubstitutionObj::st<uint64_t>,
            std::optional<ConstraintSubstitutionObj::tree>>::inr(
            std::make_optional<ConstraintSubstitutionObj::tree>(tree::leaf()));
    // Tail recursion as a loop.
    const List<ConstraintSubstitutionObj::st<ConstraintSubstitutionObj::pt>> *cur_l42 =
        &l42;
    while (true) {
      if (std::holds_alternative<List<
              ConstraintSubstitutionObj::st<ConstraintSubstitutionObj::pt>>::Nil>(
              cur_l42->v())) {
        return Sum<ConstraintSubstitutionObj::st<uint64_t>,
                   std::optional<ConstraintSubstitutionObj::tree>>::inr(
            std::optional<ConstraintSubstitutionObj::tree>());
      } else {
        const auto &[_, rest45] =
            std::get<
                List<ConstraintSubstitutionObj::st<
                    ConstraintSubstitutionObj::pt>>::Cons>(cur_l42->v());
        cur_l42 = rest45.get();
      }
    }
  } else {
    return Sum<ConstraintSubstitutionObj::st<uint64_t>,
               std::optional<ConstraintSubstitutionObj::tree>>::inr(
        std::make_optional<ConstraintSubstitutionObj::tree>(tree::leaf()));
  }
}
