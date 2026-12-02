#include "dependent_return_unit_probe.h"

crane::obj DependentReturnUnitProbe::dep(Bool_ b) {
  switch (b) {
  case Bool_::TRUE_: {
    return Unit::TT;
  }
  case Bool_::FALSE_: {
    return Bool_::FALSE_;
  }
  default:
    std::unreachable();
  }
}
