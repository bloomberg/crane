#include "local_fix_higher_order_probe.h"

Nat LocalFixHigherOrderProbe::sample(const Nat &n) {
  const crane::fn<Nat(Nat)> &k = [](Nat x) { return x; };
  // Tail recursion as a loop.
  const Nat *cur_n0 = &n;
  crane::fn<Nat(Nat)> cur_k = k;
  while (true) {
    if (std::holds_alternative<Nat::O>(cur_n0->v())) {
      return cur_k(Nat::o());
    } else {
      const auto &[n_] = std::get<Nat::S>(cur_n0->v());
      const Nat &n_value_ = *n_;
      cur_n0 = &n_value_;
      cur_k = [=](const Nat &x) { return cur_k(Nat::s(x)); };
    }
  }
}
