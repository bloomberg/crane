#include "itree_interp.h"

std::optional<Nat> ItreeInterp::run(const Nat &fuel,
                                    const Itree<ItreeInterp::noE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<ItreeInterp::noE, Nat, Itree<ItreeInterp::noE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<
          ItreeF<ItreeInterp::noE, Nat, Itree<ItreeInterp::noE, Nat>>::RetF>(
          _sv0.v());
      return std::make_optional<Nat>(r);
    } else if (
        std::holds_alternative<
            ItreeF<ItreeInterp::noE, Nat, Itree<ItreeInterp::noE, Nat>>::TauF>(
            _sv0.v())) {
      const auto &[t_] = std::get<
          ItreeF<ItreeInterp::noE, Nat, Itree<ItreeInterp::noE, Nat>>::TauF>(
          _sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
