#include "SepExtFunctorInclude.h"

#include "Datatypes.h"
#include "Nat.h"
#include "Ord.h"

namespace SepExtFunctorInclude {
bool NatOrd::leb(const Datatypes::Nat &n, const Datatypes::Nat &m) {
  return Nat::leb(n, m);
}
} // namespace SepExtFunctorInclude
