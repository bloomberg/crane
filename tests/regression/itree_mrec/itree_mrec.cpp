#include "itree_mrec.h"

Itree<ItreeMrec::noE, Nat> ItreeMrec::sum_to(const Nat &n) {
  return Recursion::mrec<ItreeMrec::callE, ItreeMrec::noE, Nat>(
      []<typename T>(std::type_identity<T>, const ItreeMrec::callE &x) {
        return body<T>(x);
      },
      callE::call(n));
}

std::optional<Nat> ItreeMrec::run(const Nat &fuel,
                                  const Itree<ItreeMrec::noE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<ItreeMrec::noE, Nat, Itree<ItreeMrec::noE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<
          ItreeF<ItreeMrec::noE, Nat, Itree<ItreeMrec::noE, Nat>>::RetF>(
          _sv0.v());
      return std::make_optional<Nat>(r);
    } else if (std::holds_alternative<ItreeF<ItreeMrec::noE, Nat,
                                             Itree<ItreeMrec::noE, Nat>>::TauF>(
                   _sv0.v())) {
      const auto &[t_] = std::get<
          ItreeF<ItreeMrec::noE, Nat, Itree<ItreeMrec::noE, Nat>>::TauF>(
          _sv0.v());
      return run(*f, t_);
    } else {
      throw std::logic_error("absurd case");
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
