#include "itree_reified_bind_in_pure_function.h"

std::shared_ptr<ITree<uint64_t>> ItreeReifiedBindInPureFunction::p1() {
  return itree_bind(itree_trigger(logE::log(UINT64_C(1))),
                    [](std::monostate) { return itree_ret(UINT64_C(7)); });
}
