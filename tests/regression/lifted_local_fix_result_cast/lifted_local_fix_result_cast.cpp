#include "lifted_local_fix_result_cast.h"

bool LiftedLocalFixResultCast::f(uint64_t) {
  return f_crane_go(List<LiftedLocalFixResultCast::pt>::cons(
      pt{UINT64_C(1), true}, List<LiftedLocalFixResultCast::pt>::nil()),
                    pt{UINT64_C(0), false})
             .py;
}
