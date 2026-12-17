#include "sigt_dependent_lambda_binder_type.h"

Nat SigtDependentLambdaBinderType::run(const SigT<
    SigtDependentLambdaBinderType::Key,
    Prod<crane::fn<Bool_(crane::obj)>,
         crane::fn<
             SigtDependentLambdaBinderType::Res<Nat, crane::obj>(crane::obj)>>> &e) {
  const auto &[x, e0] = e;
  switch (x) {
  case Key::KA: {
    const auto &[p, f] = e0;
    switch (p(Prod<crane::obj, crane::obj>::pair(
                Nat::s(Nat::s(Nat::o())), Nat::s(Nat::s(Nat::s(Nat::o())))))) {
    case Bool_::TRUE_: {
      auto &&_sv1 = f(Prod<crane::obj, crane::obj>::pair(
          Nat::s(Nat::s(Nat::o())), Nat::s(Nat::s(Nat::s(Nat::o())))));
      if (std::holds_alternative<
              SigtDependentLambdaBinderType::Res<Nat, crane::obj>::ROk>(
              _sv1.v())) {
        const auto &[v] =
            std::get<SigtDependentLambdaBinderType::Res<Nat, crane::obj>::ROk>(
                _sv1.v());
        return crane::any_cast<Nat>(v);
      } else {
        const auto &[m] =
            std::get<SigtDependentLambdaBinderType::Res<Nat, crane::obj>::RErr>(
                _sv1.v());
        return crane::any_cast<Nat>(m);
      }
      break;
    }
    case Bool_::FALSE_: {
      return Nat::o();
    }
    default:
      std::unreachable();
    }
    break;
  }
  case Key::KB: {
    return Nat::o();
  }
  default:
    std::unreachable();
  }
}
