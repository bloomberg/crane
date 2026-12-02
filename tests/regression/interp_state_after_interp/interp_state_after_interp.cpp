#include "interp_state_after_interp.h"

std::optional<Nat> InterpStateAfterInterp::first_out(
    const Nat &fuel, const Itree<Sum1<InterpStateAfterInterp::outE,
                                      InterpStateAfterInterp::noE, crane::obj>,
                                 std::pair<Nat, Nat>> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<Sum1<InterpStateAfterInterp::outE,
                        InterpStateAfterInterp::noE, crane::obj>,
                   std::pair<Nat, Nat>,
                   Itree<Sum1<InterpStateAfterInterp::outE,
                              InterpStateAfterInterp::noE, crane::obj>,
                         std::pair<Nat, Nat>>>::RetF>(_sv0.v())) {
      return std::optional<Nat>();
    } else if (std::holds_alternative<ItreeF<
                   Sum1<InterpStateAfterInterp::outE,
                        InterpStateAfterInterp::noE, crane::obj>,
                   std::pair<Nat, Nat>,
                   Itree<Sum1<InterpStateAfterInterp::outE,
                              InterpStateAfterInterp::noE, crane::obj>,
                         std::pair<Nat, Nat>>>::TauF>(_sv0.v())) {
      const auto &[t_] = std::get<
          ItreeF<Sum1<InterpStateAfterInterp::outE, InterpStateAfterInterp::noE,
                      crane::obj>,
                 std::pair<Nat, Nat>,
                 Itree<Sum1<InterpStateAfterInterp::outE,
                            InterpStateAfterInterp::noE, crane::obj>,
                       std::pair<Nat, Nat>>>::TauF>(_sv0.v());
      return first_out(*f, t_);
    } else {
      const auto &[e, _] = std::get<
          ItreeF<Sum1<InterpStateAfterInterp::outE, InterpStateAfterInterp::noE,
                      crane::obj>,
                 std::pair<Nat, Nat>,
                 Itree<Sum1<InterpStateAfterInterp::outE,
                            InterpStateAfterInterp::noE, crane::obj>,
                       std::pair<Nat, Nat>>>::VisF>(_sv0.v());
      if (std::holds_alternative<
              Sum1<InterpStateAfterInterp::outE, InterpStateAfterInterp::noE,
                   crane::obj>::Inl1>(e.v())) {
        const auto &[o] = std::get<
            Sum1<InterpStateAfterInterp::outE, InterpStateAfterInterp::noE,
                 crane::obj>::Inl1>(e.v());
        const auto &[n] = o;
        return std::make_optional<Nat>(n);
      } else {
        throw std::logic_error("absurd case");
      }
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

crane::obj Function::Inr_sum1(crane::obj x) {
  return Sum1<crane::obj, crane::obj, crane::obj>::inr1(x);
}
