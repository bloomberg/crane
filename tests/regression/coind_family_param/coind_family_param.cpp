#include "coind_family_param.h"

CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat>
CoindFamilyParam::count(const Nat &n, const Nat &acc) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return tree<CoindFamilyParam::voidE, Nat>::go(
        treeF<CoindFamilyParam::voidE, Nat,
              CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat>>::retf(acc));
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    const Nat &n_value_ = *n_;
    return tree<CoindFamilyParam::voidE, Nat>::lazy_(
        [=, acc = acc, n_value_ = n_value_]() mutable -> CoindFamilyParam::tree<
            CoindFamilyParam::voidE,
            Nat>::Go {
          return {
              treeF<CoindFamilyParam::voidE, Nat,
                    CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat>>::tauf(
                  count(n_value_, Nat::s(acc)))};
        });
  }
}

std::optional<Nat> CoindFamilyParam::run(
    const Nat &fuel,
    const CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = observe<CoindFamilyParam::voidE, Nat>(t);
    if (std::holds_alternative<CoindFamilyParam::treeF<
            CoindFamilyParam::voidE, Nat,
            CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] =
          std::get<CoindFamilyParam::treeF<
              CoindFamilyParam::voidE, Nat,
              CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat>>::RetF>(
              _sv0.v());
      return std::make_optional<Nat>(r);
    } else if (std::holds_alternative<CoindFamilyParam::treeF<
                   CoindFamilyParam::voidE, Nat,
                   CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat>>::TauF>(
                   _sv0.v())) {
      const auto &[t_] =
          std::get<CoindFamilyParam::treeF<
              CoindFamilyParam::voidE, Nat,
              CoindFamilyParam::tree<CoindFamilyParam::voidE, Nat>>::TauF>(
              _sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}
