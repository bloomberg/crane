#include "interp_case_handler_bad_any_cast.h"

uint64_t
InterpCaseHandlerBadAnyCast::obv(const std::shared_ptr<ITree<uint64_t>> &t0) {
  auto _cs = runv<uint64_t>(500, t0);
  if (_cs.has_value()) {
    const uint64_t &n = *_cs;
    return n;
  }
  return 0;
}
