#include "handler_case_has_no_name.h"

std::shared_ptr<ITree<Nat>> HandlerCaseHasNoName::use(const Nat &n) {
  return Interp::template interp<
      MonadIter_itree<Eff<crane::obj>>, Monad_itree<Eff<crane::obj>>,
      Functor_itree<Eff<crane::obj>>, Sum1<AE, BE, crane::obj>, Nat>(
      []<typename T>(std::type_identity<T>,
                     Sum1<AE, BE, T> x0_) { return h<T>(std::move(x0_)); },
      itree_ret(n));
}
