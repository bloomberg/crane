#include "nested_action_result_typed_fit_ir.h"

uint64_t NestedActionResultTypedFitIr::t() {
  auto go = [](uint64_t n, uint64_t x) -> crane::fn<crane::fn<uint64_t()>()> {
    while (n != 0) {
      ++x;
      --n;
    }
    return [=]() {
      return [=]() { return x; };
    };
  };
  crane::fn<crane::fn<uint64_t()>()> a = go(UINT64_C(1), UINT64_C(1));
  crane::fn<uint64_t()> b = a();
  return b();
}
