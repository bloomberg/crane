#include "loop_transform_reassigns_closure_typed_var.h"

Lst<Nat> run() {
  return Lst<Nat>::cons(
      Nat::s(Nat::o()),
      Lst<Nat>::cons(Nat::s(Nat::s(Nat::o())), Lst<Nat>::nil()))
             .go(Nat::s(Nat::s(Nat::s(Nat::o()))));
}
