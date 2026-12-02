#include "runtime_block_invariants.h"

RuntimeBlockInvariants::stream RuntimeBlockInvariants::from(uint64_t n) {
  return stream::lazy_([=]() mutable -> RuntimeBlockInvariants::stream::SCons {
    return {n, from(n + 1)};
  });
}

uint64_t RuntimeBlockInvariants::hd(const RuntimeBlockInvariants::stream &s) {
  const auto &[x, _] = std::get<RuntimeBlockInvariants::stream::SCons>(s.v());
  return x;
}
