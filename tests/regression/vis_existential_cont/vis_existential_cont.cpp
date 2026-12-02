#include "vis_existential_cont.h"

std::optional<Nat> VisExistentialCont::answer(
    const Nat &,
    const VisExistentialCont::tree<VisExistentialCont::askE, Nat> &t0) {
  auto &&_sv = observe<VisExistentialCont::askE, Nat>(t0);
  if (std::holds_alternative<VisExistentialCont::treeF<
          VisExistentialCont::askE, Nat,
          VisExistentialCont::tree<VisExistentialCont::askE, Nat>>::RetF>(
          _sv.v())) {
    const auto &[r] =
        std::get<VisExistentialCont::treeF<
            VisExistentialCont::askE, Nat,
            VisExistentialCont::tree<VisExistentialCont::askE, Nat>>::RetF>(
            _sv.v());
    return std::make_optional<Nat>(r);
  } else if (
      std::holds_alternative<VisExistentialCont::treeF<
          VisExistentialCont::askE, Nat,
          VisExistentialCont::tree<VisExistentialCont::askE, Nat>>::TauF>(
          _sv.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[e, k] =
        std::get<VisExistentialCont::treeF<
            VisExistentialCont::askE, Nat,
            VisExistentialCont::tree<VisExistentialCont::askE, Nat>>::VisF>(
            _sv.v());
    const auto &[n] = e;
    auto &&_sv1 = observe<VisExistentialCont::askE, Nat>(k(n));
    if (std::holds_alternative<VisExistentialCont::treeF<
            VisExistentialCont::askE, Nat,
            VisExistentialCont::tree<VisExistentialCont::askE, Nat>>::RetF>(
            _sv1.v())) {
      const auto &[r] = std::get<VisExistentialCont::treeF<
          VisExistentialCont::askE, Nat,
          VisExistentialCont::tree<VisExistentialCont::askE, Nat>>::RetF>(
          _sv1.v());
      return std::make_optional<Nat>(r);
    } else {
      return std::optional<Nat>();
    }
  }
}
