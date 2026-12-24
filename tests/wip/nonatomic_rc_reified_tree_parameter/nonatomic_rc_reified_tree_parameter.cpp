#include "nonatomic_rc_reified_tree_parameter.h"

uint64_t NonatomicRcReifiedTreeParameter::obv(
    const std::shared_ptr<ITree<uint64_t>> &t0) {
  auto _cs = runv<uint64_t>(500, t0);
  if (_cs.has_value()) {
    const uint64_t &n = *_cs;
    return n;
  }
  return 0;
}

std::shared_ptr<ITree<uint64_t>>
NonatomicRcReifiedTreeParameter::idt(const crane::rc<ITree<uint64_t>> &t0) {
  return itree_tau(t0);
}
