#include "sig_fun_param_result_cast.h"

uint64_t
SigFunParamResultCast::apply_sig(const crane::fn<uint64_t(uint64_t)> &p,
                                 uint64_t e) {
  // Precondition: (g 0) == 0
  return p(e);
}
