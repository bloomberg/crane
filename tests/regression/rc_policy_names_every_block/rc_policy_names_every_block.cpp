#include "rc_policy_names_every_block.h"

RcPolicyNamesEveryBlock::stream RcPolicyNamesEveryBlock::from(uint64_t n) {
  return stream::lazy_([=]() mutable -> RcPolicyNamesEveryBlock::stream::SCons {
    return {n, from(n + 1)};
  });
}

uint64_t RcPolicyNamesEveryBlock::hd(const RcPolicyNamesEveryBlock::stream &s) {
  const auto &[x, _] = std::get<RcPolicyNamesEveryBlock::stream::SCons>(s.v());
  return x;
}
