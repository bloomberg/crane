#include "match_observe_alias_family.h"

std::optional<Nat> MatchObserveAliasFamily::run(
    const Nat &fuel, const Itree<Sum1<MatchObserveAliasFamily::aE<Nat>,
                                      MatchObserveAliasFamily::BE, crane::obj>,
                                 Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<Sum1<MatchObserveAliasFamily::aE<Nat>,
                        MatchObserveAliasFamily::BE, crane::obj>,
                   Nat, Itree<Sum1<MatchObserveAliasFamily::aE<Nat>,
                                   MatchObserveAliasFamily::BE, crane::obj>,
                              Nat>>::RetF>(_sv0.v())) {
      const auto &[r] = std::get<
          ItreeF<Sum1<MatchObserveAliasFamily::aE<Nat>,
                      MatchObserveAliasFamily::BE, crane::obj>,
                 Nat, Itree<Sum1<MatchObserveAliasFamily::aE<Nat>,
                                 MatchObserveAliasFamily::BE, crane::obj>,
                            Nat>>::RetF>(_sv0.v());
      return std::make_optional<Nat>(r);
    } else if (std::holds_alternative<ItreeF<
                   Sum1<MatchObserveAliasFamily::aE<Nat>,
                        MatchObserveAliasFamily::BE, crane::obj>,
                   Nat, Itree<Sum1<MatchObserveAliasFamily::aE<Nat>,
                                   MatchObserveAliasFamily::BE, crane::obj>,
                              Nat>>::TauF>(_sv0.v())) {
      const auto &[t_] = std::get<
          ItreeF<Sum1<MatchObserveAliasFamily::aE<Nat>,
                      MatchObserveAliasFamily::BE, crane::obj>,
                 Nat, Itree<Sum1<MatchObserveAliasFamily::aE<Nat>,
                                 MatchObserveAliasFamily::BE, crane::obj>,
                            Nat>>::TauF>(_sv0.v());
      return run(*f, t_);
    } else {
      return std::optional<Nat>();
    }
  }
}
