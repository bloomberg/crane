#include "curried_tvar_instantiation.h"

Nat CurriedTvarInstantiation::ex(const Nat &x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto apply_all_1 =
      crane::immortal(apply_all<crane::fn<Nat(Nat)>>(
          List<crane::fn<crane::fn<Nat(Nat)>(crane::fn<Nat(Nat)>)>>::cons(
              [](crane::fn<Nat(Nat)> g) { return g; },
              List<crane::fn<crane::fn<Nat(Nat)>(crane::fn<Nat(Nat)>)>>::nil()),
          [](const Nat &x0) { return Nat::s(x0); }));
  return apply_all_1(x);
}
