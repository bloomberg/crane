#include "curried_action_unannotated_any_cast.h"

CurriedActionUnannotatedAnyCast::entry CurriedActionUnannotatedAnyCast::rule(
    List<CurriedActionUnannotatedAnyCast::Sym> ys,
    CurriedActionUnannotatedAnyCast::curried<Nat> f) {
  return SigT<List<CurriedActionUnannotatedAnyCast::Sym>,
              crane::fn<Nat(crane::obj)>>::existt(
      ys, crane::fn<Nat(crane::obj)>([=, f = std::move(f)](const crane::obj &vs)
                                         -> Nat {
            return uncurry<Nat>(ys, f, vs);
          }));
}

Nat CurriedActionUnannotatedAnyCast::run(const SigT<
    List<CurriedActionUnannotatedAnyCast::Sym>,
    crane::fn<Nat(crane::obj)>> &e) {
  const auto &[x, f] = e;
  if (std::holds_alternative<List<CurriedActionUnannotatedAnyCast::Sym>::Nil>(
          x.v())) {
    return Nat::o();
  }
  const auto &[s, l] =
      std::get<List<CurriedActionUnannotatedAnyCast::Sym>::Cons>(x.v());
  switch (s) {
  case Sym::TNAT: {
    if (std::holds_alternative<List<CurriedActionUnannotatedAnyCast::Sym>::Nil>(
            l->v())) {
      return Nat::o();
    }
    const auto &[s0, l0] =
        std::get<List<CurriedActionUnannotatedAnyCast::Sym>::Cons>(l->v());
    switch (s0) {
    case Sym::TNAT: {
      if (std::holds_alternative<
              List<CurriedActionUnannotatedAnyCast::Sym>::Nil>(l0->v())) {
        return f(Prod<crane::obj, Prod<crane::obj, crane::obj>>::pair(
            Nat::s(Nat::s(Nat::o())),
            Prod<crane::obj, crane::obj>::pair(Nat::s(Nat::s(Nat::s(Nat::o()))),
                                               Unit::TT)));
      }
      return Nat::o();
      break;
    }
    case Sym::TBOOL: {
      return Nat::o();
    }
    default:
      std::unreachable();
    }
    break;
  }
  case Sym::TBOOL: {
    return Nat::o();
  }
  default:
    std::unreachable();
  }
}
