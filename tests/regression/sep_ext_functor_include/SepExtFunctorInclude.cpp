#include "SepExtFunctorInclude.h"

#include "Datatypes.h"
#include "Nat.h"
#include "Ord.h"

namespace SepExtFunctorInclude {
bool NatOrd::leb(const Datatypes::Nat &n, const Datatypes::Nat &m) {
  return Nat::leb(n, m);
}

const bool gt_two_one =
    T::gtb(Datatypes::Nat::s(Datatypes::Nat::s(Datatypes::Nat::o())),
           Datatypes::Nat::s(Datatypes::Nat::o()));
} // namespace SepExtFunctorInclude
