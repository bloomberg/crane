#include "functor_alias_arrow_fold_acc.h"

List<crane::fn<FunctorAliasArrowFoldAcc::st<uint64_t>(uint64_t)>>
FunctorAliasArrowFoldAcc::h2(const List<bool> &l) {
  return l.template fold_left<
      List<crane::fn<FunctorAliasArrowFoldAcc::st<uint64_t>(uint64_t)>>>(
      [](List<crane::fn<FunctorAliasArrowFoldAcc::st<uint64_t>(uint64_t)>> acc,
         bool) { return acc; },
      List<crane::fn<FunctorAliasArrowFoldAcc::st<uint64_t>(uint64_t)>>::cons(
          [](uint64_t) {
            return [](uint64_t s) { return std::make_pair(UINT64_C(0), s); };
          },
          List<crane::fn<FunctorAliasArrowFoldAcc::st<uint64_t>(uint64_t)>>::nil()));
}
