#include "itree_interp_state.h"

std::optional<std::pair<Nat, Nat>> ItreeInterpState::run(
    const Nat &fuel,
    const Itree<ItreeInterpState::noE, std::pair<Nat, Nat>> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<std::pair<Nat, Nat>>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<ItreeInterpState::noE, std::pair<Nat, Nat>,
                   Itree<ItreeInterpState::noE, std::pair<Nat, Nat>>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<
          ItreeF<ItreeInterpState::noE, std::pair<Nat, Nat>,
                 Itree<ItreeInterpState::noE, std::pair<Nat, Nat>>>::RetF>(
          _sv0.v());
      return std::make_optional<std::pair<Nat, Nat>>(r);
    } else if (std::holds_alternative<ItreeF<
                   ItreeInterpState::noE, std::pair<Nat, Nat>,
                   Itree<ItreeInterpState::noE, std::pair<Nat, Nat>>>::TauF>(
                   _sv0.v())) {
      const auto &[t_] = std::get<
          ItreeF<ItreeInterpState::noE, std::pair<Nat, Nat>,
                 Itree<ItreeInterpState::noE, std::pair<Nat, Nat>>>::TauF>(
          _sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
