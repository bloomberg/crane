#include "sig_fun_param_result_cast.h"

uint64_t
SigFunParamResultCast::apply_sig(const crane::fn<uint64_t(uint64_t)> &x0_,
                                 uint64_t x1_) {
  // Precondition: (g 0) == 0
  return x0_(x1_);
}
