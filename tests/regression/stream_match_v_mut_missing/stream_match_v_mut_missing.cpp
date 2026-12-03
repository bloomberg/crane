#include "stream_match_v_mut_missing.h"

std::pair<uint64_t, uint64_t> StreamMatchVMutMissing::g(uint64_t n) {
  List<StreamMatchVMutMissing::stream> l =
      List<StreamMatchVMutMissing::stream>::nil();
  if (std::holds_alternative<List<StreamMatchVMutMissing::stream>::Nil>(l.v())) {
    return std::make_pair(UINT64_C(0), UINT64_C(0));
  }
  const auto &[e, _] =
      std::get<List<StreamMatchVMutMissing::stream>::Cons>(l.v());
  const auto &[h, _] = std::get<StreamMatchVMutMissing::stream::SCons>(e.v());
  return std::make_pair(n, h);
}
