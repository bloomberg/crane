#include "vis_cont_type.h"

std::optional<Nat>
VisContType::run(const Nat &fuel,
                 const VisContType::tree<VisContType::noE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = observe<VisContType::noE, Nat>(t);
    if (std::holds_alternative<
            VisContType::treeF<VisContType::noE, Nat,
                               VisContType::tree<VisContType::noE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<
          VisContType::treeF<VisContType::noE, Nat,
                             VisContType::tree<VisContType::noE, Nat>>::RetF>(
          _sv0.v());
      return std::make_optional<Nat>(r);
    } else if (std::holds_alternative<VisContType::treeF<
                   VisContType::noE, Nat,
                   VisContType::tree<VisContType::noE, Nat>>::TauF>(_sv0.v())) {
      const auto &[t_] = std::get<
          VisContType::treeF<VisContType::noE, Nat,
                             VisContType::tree<VisContType::noE, Nat>>::TauF>(
          _sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}
