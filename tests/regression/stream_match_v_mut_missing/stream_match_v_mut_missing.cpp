#include "stream_match_v_mut_missing.h"

std::pair<uint64_t, uint64_t> StreamMatchVMutMissing::g(uint64_t n) {
  List<StreamMatchVMutMissing::stream> l =
      List<StreamMatchVMutMissing::stream>::nil();
  if (std::holds_alternative<typename List<StreamMatchVMutMissing::stream>::Nil>(
          l.v_mut())) {
    return std::make_pair(UINT64_C(0), UINT64_C(0));
  } else {
    auto &[a0, _] = std::get<
        typename List<StreamMatchVMutMissing::stream>::Cons>(l.v_mut());
    const auto &[a00, _] =
        std::get<typename StreamMatchVMutMissing::stream::SCons>(a0.v());
    return std::make_pair(n, a00);
  }
}
