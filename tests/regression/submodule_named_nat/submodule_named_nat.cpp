#include "submodule_named_nat.h"

::Nat SubmoduleNamedNat::Nat::succ(const ::Nat &n) { return ::Nat::s(n); }

::Nat SubmoduleNamedNat::run(const ::Nat &n) { return Nat::succ(n); }
