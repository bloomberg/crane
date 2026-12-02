#include "mrec_handler_branch_types.h"

std::optional<Sum<Nat, Nat>> MrecHandlerBranchTypes::run(
    const Nat &fuel,
    const Itree<Sum1<MrecHandlerBranchTypes::extE<Nat>,
                     MrecHandlerBranchTypes::FailE, crane::obj>,
                Sum<Nat, Nat>> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Sum<Nat, Nat>>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<Sum1<MrecHandlerBranchTypes::extE<Nat>,
                        MrecHandlerBranchTypes::FailE, crane::obj>,
                   Sum<Nat, Nat>,
                   Itree<Sum1<MrecHandlerBranchTypes::extE<Nat>,
                              MrecHandlerBranchTypes::FailE, crane::obj>,
                         Sum<Nat, Nat>>>::RetF>(_sv0.v())) {
      const auto &[r] = std::get<ItreeF<
          Sum1<MrecHandlerBranchTypes::extE<Nat>, MrecHandlerBranchTypes::FailE,
               crane::obj>,
          Sum<Nat, Nat>, Itree<Sum1<MrecHandlerBranchTypes::extE<Nat>,
                                    MrecHandlerBranchTypes::FailE, crane::obj>,
                               Sum<Nat, Nat>>>::RetF>(_sv0.v());
      return std::make_optional<Sum<Nat, Nat>>(r);
    } else if (std::holds_alternative<ItreeF<
                   Sum1<MrecHandlerBranchTypes::extE<Nat>,
                        MrecHandlerBranchTypes::FailE, crane::obj>,
                   Sum<Nat, Nat>,
                   Itree<Sum1<MrecHandlerBranchTypes::extE<Nat>,
                              MrecHandlerBranchTypes::FailE, crane::obj>,
                         Sum<Nat, Nat>>>::TauF>(_sv0.v())) {
      const auto &[t_] = std::get<ItreeF<
          Sum1<MrecHandlerBranchTypes::extE<Nat>, MrecHandlerBranchTypes::FailE,
               crane::obj>,
          Sum<Nat, Nat>, Itree<Sum1<MrecHandlerBranchTypes::extE<Nat>,
                                    MrecHandlerBranchTypes::FailE, crane::obj>,
                               Sum<Nat, Nat>>>::TauF>(_sv0.v());
      return run(*f, t_);
    } else {
      return std::optional<Sum<Nat, Nat>>();
    }
  }
}
