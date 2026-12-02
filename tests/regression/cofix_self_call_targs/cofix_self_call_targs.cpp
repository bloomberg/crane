#include "cofix_self_call_targs.h"

std::optional<Nat> CofixSelfCallTargs::run(
    const Nat &fuel,
    const CofixSelfCallTargs::tree<CofixSelfCallTargs::noE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = observe<CofixSelfCallTargs::noE, Nat>(t);
    if (std::holds_alternative<CofixSelfCallTargs::treeF<
            CofixSelfCallTargs::noE, Nat,
            CofixSelfCallTargs::tree<CofixSelfCallTargs::noE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<CofixSelfCallTargs::treeF<
          CofixSelfCallTargs::noE, Nat,
          CofixSelfCallTargs::tree<CofixSelfCallTargs::noE, Nat>>::RetF>(
          _sv0.v());
      return std::make_optional<Nat>(r);
    } else if (
        std::holds_alternative<CofixSelfCallTargs::treeF<
            CofixSelfCallTargs::noE, Nat,
            CofixSelfCallTargs::tree<CofixSelfCallTargs::noE, Nat>>::TauF>(
            _sv0.v())) {
      const auto &[t_] = std::get<CofixSelfCallTargs::treeF<
          CofixSelfCallTargs::noE, Nat,
          CofixSelfCallTargs::tree<CofixSelfCallTargs::noE, Nat>>::TauF>(
          _sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}
