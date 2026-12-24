#include "case_state_handlers_unmapped_typed_fit_ir.h"

uint64_t CaseStateHandlersUnmappedTypedFitIr::obv2(
    const Itree<CaseStateHandlersUnmappedTypedFitIr::voidE,
                std::pair<uint64_t, uint64_t>> &t0) {
  auto _cs = runv<std::pair<uint64_t, uint64_t>>(500, t0);
  if (_cs.has_value()) {
    const std::pair<uint64_t, uint64_t> &p = *_cs;
    const auto &[a, b] = p;
    return a * 31 + b;
  } else {
    return 0;
  }
}

crane::obj Function::Case_sum1(const IFun<crane::obj, crane::obj> &x,
                               const IFun<crane::obj, crane::obj> &x0,
                               crane::obj x1) {
  return case_sum1(
      [=, x = x]<typename T>(std::type_identity<T>, const auto &x2) {
        return x(x2);
      },
      [=, x0 = x0]<typename T>(std::type_identity<T>, const auto &x2) {
        return x0(x2);
      },
      crane::any_cast<Sum1<crane::obj, crane::obj, crane::obj>>(x1));
}
