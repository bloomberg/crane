#include "itree_case_handler.h"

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

std::optional<Nat>
ItreeCaseHandler::run(const Nat &fuel,
                      const Itree<ItreeCaseHandler::noE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<ItreeF<ItreeCaseHandler::noE, Nat,
                                      Itree<ItreeCaseHandler::noE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] =
          std::get<ItreeF<ItreeCaseHandler::noE, Nat,
                          Itree<ItreeCaseHandler::noE, Nat>>::RetF>(_sv0.v());
      return std::make_optional<Nat>(r);
    } else if (
        std::holds_alternative<ItreeF<ItreeCaseHandler::noE, Nat,
                                      Itree<ItreeCaseHandler::noE, Nat>>::TauF>(
            _sv0.v())) {
      const auto &[t_] =
          std::get<ItreeF<ItreeCaseHandler::noE, Nat,
                          Itree<ItreeCaseHandler::noE, Nat>>::TauF>(_sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
    }
  }
}
