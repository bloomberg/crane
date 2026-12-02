#include "gadt_eval_branch_type.h"

crane::obj GadtEvalBranchType::eval(const GadtEvalBranchType::expr &e) {
  if (std::holds_alternative<GadtEvalBranchType::expr::Lit>(e.v())) {
    const auto &[n] = std::get<GadtEvalBranchType::expr::Lit>(e.v());
    return n;
  } else if (std::holds_alternative<GadtEvalBranchType::expr::Bl>(e.v())) {
    const auto &[b] = std::get<GadtEvalBranchType::expr::Bl>(e.v());
    return b;
  } else if (std::holds_alternative<GadtEvalBranchType::expr::Ite>(e.v())) {
    const auto &[c, t, f] = std::get<GadtEvalBranchType::expr::Ite>(e.v());
    return crane::any_cast<bool>(eval(*c)) ? eval(*t) : eval(*f);
  } else {
    const auto &[x, y] = std::get<GadtEvalBranchType::expr::PairE>(e.v());
    return std::make_pair(crane::obj(eval(*x)), crane::obj(eval(*y)));
  }
}
