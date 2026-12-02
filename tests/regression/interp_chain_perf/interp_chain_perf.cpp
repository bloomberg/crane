#include "interp_chain_perf.h"

Itree<InterpChainPerf::TopE<crane::obj>, Nat>
InterpChainPerf::prog(const Nat &n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto resum_inl = crane::immortal(
      CategoryOps::ReSum_inl<crane::obj, crane::fn<crane::obj(crane::obj)>>(
          [](const auto &, const auto &) { return crane::obj(); },
          [](crane::obj, crane::obj, crane::obj, const auto &x,
             crane::fn<crane::obj(crane::obj)> x0) {
            return [=, x0 = std::move(x0)](crane::obj _x0) -> crane::obj {
              return Function::Cat_IFun(
                  x,
                  crane::any_cast<IFun<crane::obj, crane::obj>>(std::move(x0)),
                  _x0);
            };
          },
          [](crane::obj, crane::obj) {
            return crane_erase_global<Function::Inl_sum1, crane::obj>();
          },
          crane::obj(),
          crane::obj(),
          crane::obj(),
          CategoryOps::ReSum_id<crane::obj, crane::fn<crane::obj(crane::obj)>>(
              [](crane::obj) {
                return crane_erase_global<Function::Id_IFun, crane::obj>();
              },
              crane::obj())));
  return ITree::iter<InterpChainPerf::TopE<crane::obj>, Nat,
                     std::pair<Nat, Nat>>(
      [=, n = n](std::pair<Nat,
                           Nat> pat)
          -> Itree<InterpChainPerf::TopE<crane::obj>, Sum<std::pair<Nat, Nat>, Nat>> {
        auto [i, acc] = std::move(pat);
        if (i.eqb(n)) {
          return Itree<InterpChainPerf::TopE<crane::obj>,
                       Sum<std::pair<Nat, Nat>, Nat>>::go(ItreeF<
              InterpChainPerf::TopE<crane::obj>, Sum<std::pair<Nat, Nat>, Nat>,
              Itree<InterpChainPerf::TopE<crane::obj>,
                    Sum<std::pair<Nat, Nat>, Nat>>>::retf(
              Sum<std::pair<Nat, Nat>, Nat>::inr(std::move(acc))));
        }
        return ITree::bind<InterpChainPerf::TopE<crane::obj>, Nat,
                           Sum<std::pair<Nat, Nat>, Nat>>(
            ITree::trigger<InterpChainPerf::TopE<crane::obj>, Nat>(
                Subevent::subevent<InterpChainPerf::GetE,
                                   Sum1<InterpChainPerf::GetE,
                                        InterpChainPerf::outE, crane::obj>,
                                   Nat>(resum_inl, GetE::GET)),
            [=, acc = std::move(acc), i = std::move(i)](Nat x) {
              return Itree<InterpChainPerf::TopE<crane::obj>,
                           Sum<std::pair<Nat, Nat>, Nat>>::go(ItreeF<
                  InterpChainPerf::TopE<crane::obj>,
                  Sum<std::pair<Nat, Nat>, Nat>,
                  Itree<InterpChainPerf::TopE<crane::obj>,
                        Sum<std::pair<Nat, Nat>, Nat>>>::retf(
                  Sum<std::pair<Nat, Nat>, Nat>::inl(
                      std::make_pair(Nat::s(i), acc.add(std::move(x))))));
            });
      },
      std::make_pair(Nat::o(), Nat::o()));
}

Itree<InterpChainPerf::BotE<crane::obj>, std::pair<Nat, Nat>>
InterpChainPerf::run_n(const Nat &n) {
  return State::interp_state<MonadIter_itree<InterpChainPerf::BotE<crane::obj>>,
                             Monad_itree<InterpChainPerf::BotE<crane::obj>>,
                             Functor_itree<InterpChainPerf::BotE<crane::obj>>,
                             InterpChainPerf::TopE<crane::obj>, Nat, Nat>(
      []<typename T>(std::type_identity<T>, InterpChainPerf::TopE<T> x) {
        return h<T>(std::move(x));
      },
      Interp::interp<MonadIter_itree<InterpChainPerf::TopE<crane::obj>>,
                     Monad_itree<InterpChainPerf::TopE<crane::obj>>,
                     Functor_itree<InterpChainPerf::TopE<crane::obj>>,
                     InterpChainPerf::TopE<crane::obj>, Nat>(
          []<typename T>(std::type_identity<T>, InterpChainPerf::TopE<T> x) {
            return intr<T>(std::move(x));
          },
          prog(n)))(Nat::o());
}

std::optional<Nat> InterpChainPerf::drive(
    const Nat &fuel,
    const Itree<Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
                std::pair<Nat, Nat>> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<ItreeF<
            Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
            std::pair<Nat, Nat>,
            Itree<Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
                  std::pair<Nat, Nat>>>::RetF>(_sv0.v())) {
      const auto &[r0] = std::get<ItreeF<
          Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
          std::pair<Nat, Nat>,
          Itree<Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
                std::pair<Nat, Nat>>>::RetF>(_sv0.v());
      const auto &[_, r] = r0;
      return std::make_optional<Nat>(r);
    } else if (
        std::holds_alternative<ItreeF<
            Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
            std::pair<Nat, Nat>,
            Itree<Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
                  std::pair<Nat, Nat>>>::TauF>(_sv0.v())) {
      const auto &[t_] = std::get<ItreeF<
          Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
          std::pair<Nat, Nat>,
          Itree<Sum1<InterpChainPerf::outE, InterpChainPerf::noE, crane::obj>,
                std::pair<Nat, Nat>>>::TauF>(_sv0.v());
      return drive(*f, t_);
    } else {
      return std::optional<Nat>();
    }
  }
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }

crane::obj Function::Cat_IFun(const IFun<crane::obj, crane::obj> &f1,
                              const IFun<crane::obj, crane::obj> &f2,
                              crane::obj e) {
  return f2(f1(e));
}

crane::obj Function::Case_sum1(IFun<crane::obj, crane::obj> x,
                               IFun<crane::obj, crane::obj> x0, crane::obj x1) {
  return case_sum1(
      [=, x = std::move(x)]<typename T>(std::type_identity<T>, const auto &x2) {
        return x(x2);
      },
      [=, x0 = std::move(x0)]<typename T>(std::type_identity<T>,
                                          const auto &x2) { return x0(x2); },
      crane::any_cast<Sum1<crane::obj, crane::obj, crane::obj>>(x1));
}

crane::obj Function::Inl_sum1(crane::obj x) {
  return Sum1<crane::obj, crane::obj, crane::obj>::inl1(x);
}
