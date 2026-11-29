#include "let_bound_monad_family.h"

Itree<crane::obj, crane::obj>
Case_sum1_Handler(Handler<crane::obj, crane::obj> x,
                  Handler<crane::obj, crane::obj> x0, crane::obj x1) {
  return Handler_Mod::template case_<crane::obj, crane::obj, crane::obj,
                                     crane::obj>(
      [=, x = std::move(x)]<typename T>(std::type_identity<T>,
                                        const auto &x0_) { return x(x0_); },
      [=, x0 = std::move(x0)]<typename T>(std::type_identity<T>,
                                          const auto &x0_) { return x0(x0_); },
      crane::any_cast<Sum1<crane::obj, crane::obj, crane::obj>>(x1));
}

Itree<LetBoundMonadFamily::BotE<crane::obj>, Nat>
LetBoundMonadFamily::gen(const Itree<
    Sum1<LetBoundMonadFamily::getE, LetBoundMonadFamily::outE, crane::obj>,
    Nat> &arg) {
  auto t =
      Monad_itree<crane::obj>::template bind<Nat, Nat>(arg, [](const Nat &x) {
        return Monad_itree<crane::obj>::template ret<Nat>(Nat::s(x));
      });
  return Interp::template interp<
      MonadIter_itree<LetBoundMonadFamily::BotE<crane::obj>>,
      Monad_itree<LetBoundMonadFamily::BotE<crane::obj>>,
      Functor_itree<LetBoundMonadFamily::BotE<crane::obj>>,
      LetBoundMonadFamily::TopE<crane::obj>, Nat>(
      []<typename T>(std::type_identity<T>,
                     LetBoundMonadFamily::TopE<T> x0_) {
        return h<T>(std::move(x0_));
      },
      t);
}

std::optional<Nat> LetBoundMonadFamily::run(
    const Nat &fuel, const Itree<Sum1<LetBoundMonadFamily::outE,
                                      LetBoundMonadFamily::noE, crane::obj>,
                                 Nat> &t) {
  if (std::holds_alternative<typename Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[a0] = std::get<typename Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<typename ItreeF<
            Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                 crane::obj>,
            Nat, Itree<Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                            crane::obj>,
                       Nat>>::RetF>(_sv0.v())) {
      const auto &[r0] = std::get<typename ItreeF<
          Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE, crane::obj>,
          Nat, Itree<Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                          crane::obj>,
                     Nat>>::RetF>(_sv0.v());
      return std::make_optional<Nat>(r0);
    } else if (std::holds_alternative<typename ItreeF<
                   Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                        crane::obj>,
                   Nat, Itree<Sum1<LetBoundMonadFamily::outE,
                                   LetBoundMonadFamily::noE, crane::obj>,
                              Nat>>::TauF>(_sv0.v())) {
      const auto &[t0] = std::get<typename ItreeF<
          Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE, crane::obj>,
          Nat, Itree<Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                          crane::obj>,
                     Nat>>::TauF>(_sv0.v());
      return run(*a0, t0);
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

crane::obj Function::Inl_sum1(crane::obj x) {
  return Sum1<crane::obj, crane::obj, crane::obj>::inl1(x);
}
