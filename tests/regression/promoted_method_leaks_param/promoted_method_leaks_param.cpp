#include "promoted_method_leaks_param.h"

std::shared_ptr<ITree<Nat>> PromotedMethodLeaksParam::use(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return raise0<Nat>(Nat::o());
  } else {
    const auto &[x, _] = std::get<List<Nat>::Cons>(l.v());
    return itree_ret(x);
  }
}
