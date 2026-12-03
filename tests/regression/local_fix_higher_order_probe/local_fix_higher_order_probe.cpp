#include "local_fix_higher_order_probe.h"

Nat LocalFixHigherOrderProbe::sample(const Nat &n) {
  const crane::fn<Nat(Nat)> &k = [](Nat x) { return x; };
  const Nat *cur_n0 = &n;
  crane::fn<Nat(Nat)> cur_k = k;
  while (const auto *s = std::get_if<Nat::S>(&cur_n0->v())) {
    const auto &[n_] = *s;
    cur_n0 = n_.get();
    cur_k = [=](const Nat &x) { return cur_k(Nat::s(x)); };
  }
  return cur_k(Nat::o());
}
