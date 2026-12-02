#include "lifted_lambda_two_users.h"

uint64_t LiftedLambdaTwoUsers::depth(const LiftedLambdaTwoUsers::t &x) {
  if (std::holds_alternative<LiftedLambdaTwoUsers::t::L>(x.v())) {
    return 0;
  } else {
    const auto &[u] = std::get<LiftedLambdaTwoUsers::t::N>(x.v());
    return depth(*u) + 1;
  }
}
