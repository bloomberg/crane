#include "loopify_shadow_in_scrutinee_call.h"

Nat LoopifyShadowInScrutineeCall::walk(const Nat &n, const List<Nat> &xs,
                                       Nat acc) {
  // Tail recursion as a loop.
  Nat cur_acc = std::move(acc);
  const Nat *cur_n = &n;
  while (true) {
    if (std::holds_alternative<Nat::O>(cur_n->v())) {
      return cur_acc;
    } else {
      const auto &[m] = std::get<Nat::S>(cur_n->v());
      auto &&_sv0 = xs.firstn(*cur_n);
      if (std::holds_alternative<List<Nat>::Nil>(_sv0.v())) {
        cur_n = m.get();
      } else {
        const auto &[y, _] = std::get<List<Nat>::Cons>(_sv0.v());
        cur_acc = cur_acc.add(y);
        cur_n = m.get();
      }
    }
  }
}
