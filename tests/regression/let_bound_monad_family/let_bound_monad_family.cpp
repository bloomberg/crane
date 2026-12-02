#include "let_bound_monad_family.h"

Itree<crane::obj, crane::obj>
Case_sum1_Handler(Handler<crane::obj, crane::obj> x,
                  Handler<crane::obj, crane::obj> x0, crane::obj x1) {
  return Handler_Mod::case_<crane::obj, crane::obj, crane::obj, crane::obj>(
      [=, x = std::move(x)]<typename T>(std::type_identity<T>, const auto &x2) {
        return x(x2);
      },
      [=, x0 = std::move(x0)]<typename T>(std::type_identity<T>,
                                          const auto &x2) { return x0(x2); },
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
  return Interp::interp<MonadIter_itree<LetBoundMonadFamily::BotE<crane::obj>>,
                        Monad_itree<LetBoundMonadFamily::BotE<crane::obj>>,
                        Functor_itree<LetBoundMonadFamily::BotE<crane::obj>>,
                        LetBoundMonadFamily::TopE<crane::obj>, Nat>(
      []<typename T>(std::type_identity<T>, LetBoundMonadFamily::TopE<T> x) {
        return h<T>(std::move(x));
      },
      t);
}

std::optional<Nat> LetBoundMonadFamily::run(
    const Nat &fuel, const Itree<Sum1<LetBoundMonadFamily::outE,
                                      LetBoundMonadFamily::noE, crane::obj>,
                                 Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                        crane::obj>,
                   Nat, Itree<Sum1<LetBoundMonadFamily::outE,
                                   LetBoundMonadFamily::noE, crane::obj>,
                              Nat>>::RetF>(_sv0.v())) {
      const auto &[r] = std::get<ItreeF<
          Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE, crane::obj>,
          Nat, Itree<Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                          crane::obj>,
                     Nat>>::RetF>(_sv0.v());
      return std::make_optional<Nat>(r);
    } else if (std::holds_alternative<
                   ItreeF<Sum1<LetBoundMonadFamily::outE,
                               LetBoundMonadFamily::noE, crane::obj>,
                          Nat, Itree<Sum1<LetBoundMonadFamily::outE,
                                          LetBoundMonadFamily::noE, crane::obj>,
                                     Nat>>::TauF>(_sv0.v())) {
      const auto &[t_] = std::get<ItreeF<
          Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE, crane::obj>,
          Nat, Itree<Sum1<LetBoundMonadFamily::outE, LetBoundMonadFamily::noE,
                          crane::obj>,
                     Nat>>::TauF>(_sv0.v());
      return run(*f, t_);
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
