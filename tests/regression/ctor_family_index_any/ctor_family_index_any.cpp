#include "ctor_family_index_any.h"

std::optional<Nat> CtorFamilyIndexAny::run(
    const Nat &fuel,
    const CtorFamilyIndexAny::tree<CtorFamilyIndexAny::noE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = observe<CtorFamilyIndexAny::noE, Nat>(t);
    if (std::holds_alternative<CtorFamilyIndexAny::treeF<
            CtorFamilyIndexAny::noE, Nat,
            CtorFamilyIndexAny::tree<CtorFamilyIndexAny::noE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<CtorFamilyIndexAny::treeF<
          CtorFamilyIndexAny::noE, Nat,
          CtorFamilyIndexAny::tree<CtorFamilyIndexAny::noE, Nat>>::RetF>(
          _sv0.v());
      return std::make_optional<Nat>(r);
    } else if (
        std::holds_alternative<CtorFamilyIndexAny::treeF<
            CtorFamilyIndexAny::noE, Nat,
            CtorFamilyIndexAny::tree<CtorFamilyIndexAny::noE, Nat>>::TauF>(
            _sv0.v())) {
      const auto &[t_] = std::get<CtorFamilyIndexAny::treeF<
          CtorFamilyIndexAny::noE, Nat,
          CtorFamilyIndexAny::tree<CtorFamilyIndexAny::noE, Nat>>::TauF>(
          _sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}
