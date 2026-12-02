#include "erased_index_fun_type.h"

crane::obj ErasedIndexFunType::dflt(const ErasedIndexFunType::ty &t) {
  if (std::holds_alternative<ErasedIndexFunType::ty::TN>(t.v())) {
    return Nat::o();
  } else {
    const auto &[_, b] = std::get<ErasedIndexFunType::ty::TF>(t.v());
    return crane_erase_fn([=, b = b](const auto &) { return dflt(*b); });
  }
}

Nat ErasedIndexFunType::ex(const Nat &t) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto dflt_1 = crane::immortal(dflt(ty::tf(ty::tn(), ty::tn())));
  return crane::any_cast<Nat>(
      crane::any_cast<crane::fn<crane::obj(crane::obj)>>(dflt_1)(crane::obj(t)));
}
