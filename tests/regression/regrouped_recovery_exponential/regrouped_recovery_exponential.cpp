#include "regrouped_recovery_exponential.h"

uint64_t RegroupedRecoveryExponential::lvl(uint64_t d) {
  if (d <= 0) {
    return UINT64_C(1);
  } else {
    uint64_t d_ = d - 1;
    return twice<crane::fn<uint64_t(uint64_t)>>(
        Datatypes::template id<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [&]() {
              uint64_t m = lvl(d_);
              return [=](crane::fn<uint64_t(uint64_t)> c) {
                return [=, c = std::move(c)](uint64_t n) { return c(n) + m; };
              };
            }()),
        [](uint64_t n) { return n; })(UINT64_C(0));
  }
}
