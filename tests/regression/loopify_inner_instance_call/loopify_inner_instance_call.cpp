#include "loopify_inner_instance_call.h"

Itree<LoopifyInnerInstanceCall::Ev, std::pair<uint64_t, uint64_t>>
LoopifyInnerInstanceCall::bumped() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto fmap = crane::immortal(
      Monads::Functor_stateT<Functor_itree<LoopifyInnerInstanceCall::Ev>,
                             uint64_t>::template fmap<uint64_t, uint64_t>(
          [](uint64_t x) { return x + 1; },
          st));
  return crane_any_cast<
      Itree<LoopifyInnerInstanceCall::Ev, std::pair<uint64_t, uint64_t>>>(
      fmap(UINT64_C(5)));
}

Itree<LoopifyInnerInstanceCall::Ev, bool> LoopifyInnerInstanceCall::check() {
  return Monad_itree<LoopifyInnerInstanceCall::Ev>::template bind<
      std::pair<uint64_t, uint64_t>, bool>(
      bumped(), [](std::pair<uint64_t, uint64_t> p) {
        return Monad_itree<LoopifyInnerInstanceCall::Ev>::template ret<bool>(
            p.first == UINT64_C(5) && p.second == UINT64_C(42));
      });
}
