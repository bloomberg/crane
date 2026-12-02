#include "function_return_branch_probe.h"

Nat FunctionReturnBranchProbe::make_adder(const Nat &n, Nat x) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return x;
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    crane::fn<Nat(Nat)> f =
        [&](Nat _x0) -> Nat { return make_adder(*n_, _x0); };
    return Nat::s(f(std::move(x)));
  }
}
