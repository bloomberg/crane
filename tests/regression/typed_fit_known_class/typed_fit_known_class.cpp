#include "typed_fit_known_class.h"

std::optional<uint64_t>
TypedFitKnownClass::answer(uint64_t fuel,
                           const Itree<TypedFitKnownClass::AskE, uint64_t> &t) {
  if (fuel == 0) {
    return std::optional<uint64_t>();
  }
  uint64_t f = fuel - 1;
  auto &&_sv = t.observe();
  if (std::holds_alternative<
          ItreeF<TypedFitKnownClass::AskE, uint64_t,
                 Itree<TypedFitKnownClass::AskE, uint64_t>>::RetF>(_sv.v())) {
    const auto &[r] =
        std::get<ItreeF<TypedFitKnownClass::AskE, uint64_t,
                        Itree<TypedFitKnownClass::AskE, uint64_t>>::RetF>(
            _sv.v());
    return std::make_optional<uint64_t>(r);
  } else if (
      std::holds_alternative<
          ItreeF<TypedFitKnownClass::AskE, uint64_t,
                 Itree<TypedFitKnownClass::AskE, uint64_t>>::TauF>(_sv.v())) {
    const auto &[t_] =
        std::get<ItreeF<TypedFitKnownClass::AskE, uint64_t,
                        Itree<TypedFitKnownClass::AskE, uint64_t>>::TauF>(
            _sv.v());
    return answer(f, t_);
  } else {
    const auto &[_, k] =
        std::get<ItreeF<TypedFitKnownClass::AskE, uint64_t,
                        Itree<TypedFitKnownClass::AskE, uint64_t>>::VisF>(
            _sv.v());
    return answer(f, k(UINT64_C(3)));
  }
}

uint64_t TypedFitKnownClass::measure_list(const List<uint64_t> &l) {
  return TypedFitKnownClass::ML::template measure<uint64_t>(l);
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
