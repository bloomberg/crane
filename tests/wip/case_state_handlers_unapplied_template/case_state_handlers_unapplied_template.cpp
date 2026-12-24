#include "case_state_handlers_unapplied_template.h"

uint64_t CaseStateHandlersUnappliedTemplate::obv2(
    const std::shared_ptr<ITree<std::pair<uint64_t, uint64_t>>> &t0) {
  auto _cs = runv<std::pair<uint64_t, uint64_t>>(500, t0);
  if (_cs.has_value()) {
    const std::pair<uint64_t, uint64_t> &p = *_cs;
    const auto &[a, b] = p;
    return a * 31 + b;
  } else {
    return 0;
  }
}
