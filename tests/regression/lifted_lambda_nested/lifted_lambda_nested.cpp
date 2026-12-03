#include "lifted_lambda_nested.h"

uint64_t LiftedLambdaNested::depth(const LiftedLambdaNested::t &x) {
  if (std::holds_alternative<LiftedLambdaNested::t::L>(x.v())) {
    return 0;
  }
  const auto &[u] = std::get<LiftedLambdaNested::t::N>(x.v());
  return depth(*u) + 1;
}
