#include "run_bot_handle_existential.h"

std::optional<Nat> RunBotHandleExistential::run(
    const Nat &fuel,
    const Itree<crane::obj, Sum<RunBotHandleExistential::Run_error, Nat>> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<ItreeF<
            crane::obj, Sum<RunBotHandleExistential::Run_error, Nat>,
            Itree<crane::obj,
                  Sum<RunBotHandleExistential::Run_error, Nat>>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<ItreeF<
          crane::obj, Sum<RunBotHandleExistential::Run_error, Nat>,
          Itree<crane::obj,
                Sum<RunBotHandleExistential::Run_error, Nat>>>::RetF>(_sv0.v());
      if (std::holds_alternative<
              Sum<RunBotHandleExistential::Run_error, Nat>::Inl>(r.v())) {
        return std::optional<Nat>();
      } else {
        const auto &[n] =
            std::get<Sum<RunBotHandleExistential::Run_error, Nat>::Inr>(r.v());
        return std::make_optional<Nat>(n);
      }
    } else if (std::holds_alternative<ItreeF<
                   crane::obj, Sum<RunBotHandleExistential::Run_error, Nat>,
                   Itree<crane::obj,
                         Sum<RunBotHandleExistential::Run_error, Nat>>>::TauF>(
                   _sv0.v())) {
      const auto &[t_] = std::get<ItreeF<
          crane::obj, Sum<RunBotHandleExistential::Run_error, Nat>,
          Itree<crane::obj,
                Sum<RunBotHandleExistential::Run_error, Nat>>>::TauF>(_sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}
