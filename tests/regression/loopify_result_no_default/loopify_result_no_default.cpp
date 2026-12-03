#include "loopify_result_no_default.h"

Itree<LoopifyResultNoDefault::Ev, uint64_t> LoopifyResultNoDefault::sum_tree() {
  return mfr<Monad_itree<LoopifyResultNoDefault::Ev>, uint64_t, uint64_t>(
      [](uint64_t r, uint64_t x) {
        return Monad_itree<LoopifyResultNoDefault::Ev>::template ret<uint64_t>(
            r + x);
      },
      List<uint64_t>::of({1, 2, 3, 4}),
      0);
}
