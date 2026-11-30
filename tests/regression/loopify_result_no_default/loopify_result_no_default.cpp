#include "loopify_result_no_default.h"

Itree<LoopifyResultNoDefault::Ev, uint64_t> LoopifyResultNoDefault::sum_tree() {
  return mfr<Monad_itree<LoopifyResultNoDefault::Ev>, uint64_t, uint64_t>(
      [](uint64_t r,
         uint64_t x) {
        return Monad_itree<LoopifyResultNoDefault::Ev>::template ret<uint64_t>(
            r + x);
      },
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(
                  UINT64_C(3),
                  List<uint64_t>::cons(UINT64_C(4), List<uint64_t>::nil())))),
      UINT64_C(0));
}
