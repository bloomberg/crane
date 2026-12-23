#include "monad_class_itree_action_performed_early.h"

uint64_t MonadClassItreeActionPerformedEarly::t() {
  return prog<MonadClassItreeActionPerformedEarly::mio>([]() {
    std::cout << "t";
    return UINT64_C(2);
  })();
}

uint64_t MonadClassItreeActionPerformedEarly::t_when() {
  whenm<MonadClassItreeActionPerformedEarly::mio>(false, []() {
    std::cout << "no";
    return std::monostate{};
  })();
  return 3;
}
