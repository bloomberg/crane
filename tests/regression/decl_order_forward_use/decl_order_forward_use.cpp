#include "decl_order_forward_use.h"

Nat::nat DeclOrderForwardUse::d(const Nat::nat &x, const Nat::nat &y) {
  return x.div(y);
}

Prod<Nat::nat, Nat::nat> Nat::divmod(const Nat::nat &x, const Nat::nat &y,
                                     const Nat::nat &q, const Nat::nat &u) {
  if (std::holds_alternative<Nat::nat::O>(x.v())) {
    return Prod<Nat::nat, Nat::nat>::pair(q, u);
  } else {
    const auto &[x_] = std::get<Nat::nat::S>(x.v());
    if (std::holds_alternative<Nat::nat::O>(u.v())) {
      return divmod(*x_, y, Nat::nat::s(q), y);
    } else {
      const auto &[u_] = std::get<Nat::nat::S>(u.v());
      return divmod(*x_, y, q, *u_);
    }
  }
}
