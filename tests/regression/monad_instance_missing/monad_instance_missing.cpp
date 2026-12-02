#include "monad_instance_missing.h"

EOU<Nat> double_(Nat n) { return EOU_monad::template ret<Nat>(n.add(n)); }

EOU<Nat> MonadInstanceMissing::use(Nat n) {
  return EOU_monad::template bind<Nat, Nat>(
      double_(std::move(n)),
      [](const Nat &x) { return EOU_monad::template ret<Nat>(Nat::s(x)); });
}
