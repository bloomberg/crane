#include "functor_modtype_via_application.h"

Nat FunctorModtypeViaApplication::YY::f(bool b) {
  if (b) {
    return Nat::s(Nat::o());
  }
  return Nat::o();
}
