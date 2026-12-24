#include "stateT_dict_arg_dropped.h"
#include <cassert>

int main() {
  // [twice 1] from state 0: two steps, each answering 1 and counting the
  // state up, so the tree returns (1, 2).
  auto t = StateTDictArgDropped::use(Nat::s(Nat::o()));
  assert(t != nullptr);
  using Tree = ITree<std::pair<Nat, env>>;
  const auto &n = t->observe();
  assert(std::holds_alternative<typename Tree::Ret>(n));
  assert(StateTDictArgDropped::check(std::get<typename Tree::Ret>(n).value));
  return 0;
}
