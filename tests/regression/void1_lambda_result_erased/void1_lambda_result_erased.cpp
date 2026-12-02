#include "void1_lambda_result_erased.h"

std::optional<Nat> Void1LambdaResultErased::run(
    const Nat &fuel,
    const Void1LambdaResultErased::tree<Void1LambdaResultErased::noE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = observe<Void1LambdaResultErased::noE, Nat>(t);
    if (std::holds_alternative<Void1LambdaResultErased::treeF<
            Void1LambdaResultErased::noE, Nat,
            Void1LambdaResultErased::tree<Void1LambdaResultErased::noE,
                                          Nat>>::RetF>(_sv0.v())) {
      const auto &[r] = std::get<Void1LambdaResultErased::treeF<
          Void1LambdaResultErased::noE, Nat,
          Void1LambdaResultErased::tree<Void1LambdaResultErased::noE,
                                        Nat>>::RetF>(_sv0.v());
      return std::make_optional<Nat>(r);
    } else if (std::holds_alternative<Void1LambdaResultErased::treeF<
                   Void1LambdaResultErased::noE, Nat,
                   Void1LambdaResultErased::tree<Void1LambdaResultErased::noE,
                                                 Nat>>::TauF>(_sv0.v())) {
      const auto &[t_] = std::get<Void1LambdaResultErased::treeF<
          Void1LambdaResultErased::noE, Nat,
          Void1LambdaResultErased::tree<Void1LambdaResultErased::noE,
                                        Nat>>::TauF>(_sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}

Void1LambdaResultErased::tree<crane::obj, Sum<std::pair<Nat, Nat>, Nat>>
Void1LambdaResultErased::step(const std::pair<Nat, Nat> &p) {
  return apply_step<crane::obj, std::pair<Nat, Nat>, Nat>(
      [](std::pair<Nat,
                   Nat> pat)
          -> Void1LambdaResultErased::tree<crane::obj, Sum<std::pair<Nat, Nat>, Nat>> {
        auto [k, acc] = std::move(pat);
        if (std::holds_alternative<Nat::O>(k.v_mut())) {
          return tree<crane::obj, Sum<std::pair<Nat, Nat>, Nat>>::go(treeF<
              crane::obj, Sum<std::pair<Nat, Nat>, Nat>,
              Void1LambdaResultErased::tree<crane::obj,
                                            Sum<std::pair<Nat, Nat>,
                                                Nat>>>::retf(
              Sum<std::pair<Nat, Nat>, Nat>::inr(std::move(acc))));
        } else {
          auto &[k_] = std::get<Nat::S>(k.v_mut());
          const Nat &k_value_ = *k_;
          return tree<crane::obj, Sum<std::pair<Nat, Nat>, Nat>>::go(treeF<
              crane::obj, Sum<std::pair<Nat, Nat>, Nat>,
              Void1LambdaResultErased::tree<crane::obj,
                                            Sum<std::pair<Nat, Nat>,
                                                Nat>>>::retf(
              Sum<std::pair<Nat, Nat>, Nat>::inl(
                  std::make_pair(k_value_, Nat::s(std::move(acc))))));
        }
      },
      p);
}

Nat Void1LambdaResultErased::first(const std::pair<Nat, Nat> &p) {
  auto &&_sv = observe(step(p));
  if (std::holds_alternative<Void1LambdaResultErased::treeF<
          crane::obj, Sum<std::pair<Nat, Nat>, Nat>,
          Void1LambdaResultErased::tree<crane::obj,
                                        Sum<std::pair<Nat, Nat>, Nat>>>::RetF>(
          _sv.v())) {
    const auto &[r] = std::get<Void1LambdaResultErased::treeF<
        crane::obj, Sum<std::pair<Nat, Nat>, Nat>,
        Void1LambdaResultErased::tree<crane::obj,
                                      Sum<std::pair<Nat, Nat>, Nat>>>::RetF>(
        _sv.v());
    if (std::holds_alternative<Sum<std::pair<Nat, Nat>, Nat>::Inl>(r.v())) {
      const auto &[p0] = std::get<Sum<std::pair<Nat, Nat>, Nat>::Inl>(r.v());
      const auto &[k, _] = p0;
      return k;
    } else {
      const auto &[a] = std::get<Sum<std::pair<Nat, Nat>, Nat>::Inr>(r.v());
      return a;
    }
  } else {
    return Nat::o();
  }
}
