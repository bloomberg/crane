#include "interp_state_dict.h"

Itree<InterpStateDict::Cnt, std::monostate> InterpStateDict::ticks(uint64_t n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto resum_id = crane::immortal(
      CategoryOps::ReSum_id<crane::obj, crane::fn<crane::obj(crane::obj)>>(
          [](crane::obj) {
            return crane_erase_global<Function::Id_IFun, crane::obj>();
          },
          crane::obj()));
  if (n == 0) {
    return Itree<InterpStateDict::Cnt, std::monostate>::go(
        ItreeF<InterpStateDict::Cnt, std::monostate,
               Itree<InterpStateDict::Cnt, std::monostate>>::retf(
            std::monostate{}));
  }
  uint64_t m = n - 1;
  return ITree::bind<InterpStateDict::Cnt, std::monostate, std::monostate>(
      ITree::trigger<InterpStateDict::Cnt, std::monostate>(
          Subevent::subevent<InterpStateDict::Cnt, InterpStateDict::Cnt,
                             std::monostate>(resum_id, Cnt::TICK)),
      [=](std::monostate) { return ticks(m); });
}

Itree<InterpStateDict::Cnt, uint64_t> InterpStateDict::prog(uint64_t n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto resum_id = crane::immortal(
      CategoryOps::ReSum_id<crane::obj, crane::fn<crane::obj(crane::obj)>>(
          [](crane::obj) {
            return crane_erase_global<Function::Id_IFun, crane::obj>();
          },
          crane::obj()));
  return ITree::bind<InterpStateDict::Cnt, std::monostate, uint64_t>(
      ticks(n), [=](std::monostate) {
        return ITree::trigger<InterpStateDict::Cnt, uint64_t>(
            Subevent::subevent<InterpStateDict::Cnt, InterpStateDict::Cnt,
                               uint64_t>(resum_id, Cnt::GET));
      });
}

Itree<crane::obj, std::pair<uint64_t, uint64_t>>
InterpStateDict::run(uint64_t n) {
  return State::interp_state<MonadIter_itree<crane::obj>,
                             Monad_itree<crane::obj>, Functor_itree<crane::obj>,
                             InterpStateDict::Cnt, uint64_t, uint64_t>(
      []<typename T>(std::type_identity<T>, InterpStateDict::Cnt x) {
        return handle<T>(x);
      },
      prog(n))(UINT64_C(0));
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
