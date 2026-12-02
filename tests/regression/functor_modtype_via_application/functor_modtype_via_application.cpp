#include "functor_modtype_via_application.h"

Nat FunctorModtypeViaApplication::YY::f(bool b) {
  return b ? Nat::s(Nat::o()) : Nat::o();
}
