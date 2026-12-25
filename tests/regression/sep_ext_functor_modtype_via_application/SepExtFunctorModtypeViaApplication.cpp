#include "SepExtFunctorModtypeViaApplication.h"

#include "Datatypes.h"
#include "Inner.h"
#include "Nat.h"

namespace SepExtFunctorModtypeViaApplication {
Datatypes::Nat YY::f(bool b) {
  return b ? Datatypes::Nat::s(Datatypes::Nat::o()) : Datatypes::Nat::o();
}

const bool res =
    Nat::eqb(Nat::add(Nat::add(H::g(true), KK::h(false)), KK2::h2(true)),
             Datatypes::Nat::s(Datatypes::Nat::s(Datatypes::Nat::o())));
} // namespace SepExtFunctorModtypeViaApplication
