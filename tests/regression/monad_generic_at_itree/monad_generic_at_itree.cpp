#include "monad_generic_at_itree.h"

uint64_t MonadGenericAtItree::t() {
  return twice<Monad_action<crane::obj>>(
      []() {
        std::cout << "a";
        return std::monostate{};
      },
      []() {
        std::cout << "b";
        return UINT64_C(4);
      })();
}

uint64_t MonadGenericAtItree::u() {
  return count<MonadIter_action<crane::obj>, Monad_action<crane::obj>>(
      []() {
        std::cout << "c";
        return std::monostate{};
      },
      2)();
}
