#include "interp_state_of_interp_reified.h"

uint64_t InterpStateOfInterpReified::obv2(
    const std::shared_ptr<ITree<std::pair<uint64_t, uint64_t>>> &t) {
  auto _cs = runv<std::pair<uint64_t, uint64_t>>(5000, t);
  if (_cs.has_value()) {
    const std::pair<uint64_t, uint64_t> &p = *_cs;
    const auto &[a, b] = p;
    return (a * 31 + b) % 10007;
  } else {
    return 10006;
  }
}

std::shared_ptr<ITree<uint64_t>> InterpStateOfInterpReified::prog16() {
  return itree_bind(itree_trigger(sum1_inl(CntE::TICK)), [](std::monostate) {
    return itree_bind(itree_trigger(sum1_inl(CntE::TICK)),
                      [](std::monostate) { return itree_ret(UINT64_C(7)); });
  });
}
