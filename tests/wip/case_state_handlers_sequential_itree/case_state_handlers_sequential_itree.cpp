#include "case_state_handlers_sequential_itree.h"

std::pair<uint64_t, uint64_t> CaseStateHandlersSequentialItree::t() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto hs_1 = crane::immortal(hs<uint64_t>(sum1_inl(CntE::RD)));
  return hs_1(UINT64_C(3))();
}
