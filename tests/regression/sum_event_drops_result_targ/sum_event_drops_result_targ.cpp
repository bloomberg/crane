#include "sum_event_drops_result_targ.h"

std::shared_ptr<ITree<std::pair<Nat, Nat>>>
SumEventDropsResultTarg::use(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return raise0<std::pair<Nat, Nat>>(Nat::o());
  } else {
    const auto &[x, _] = std::get<List<Nat>::Cons>(l.v());
    return itree_ret(std::make_pair(x, x));
  }
}
