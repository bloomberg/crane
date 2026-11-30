#include "lifted_lambda_forward_ref.h"

uint64_t LiftedLambdaForwardRef::later(const LiftedLambdaForwardRef::t &x) {
  if (std::holds_alternative<typename LiftedLambdaForwardRef::t::L>(x.v())) {
    return 1;
  } else {
    return 2;
  }
}
