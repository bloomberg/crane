#include "den_value_not_deep_erased.h"

uint64_t DenValueNotDeepErased::size(const DenValueNotDeepErased::ty &t,
                                     DenValueNotDeepErased::den n) {
  if (std::holds_alternative<DenValueNotDeepErased::ty::TNat>(t.v())) {
    return crane::any_cast<uint64_t>(std::move(n));
  } else {
    const auto &[a] = std::get<DenValueNotDeepErased::ty::TList>(t.v());
    const DenValueNotDeepErased::ty &a_value = *a;
    return List<DenValueNotDeepErased::den>(
        crane::any_cast<List<crane::obj>>(std::move(n)))
               .template fold_left<uint64_t>(
        [=, a_value = a_value](uint64_t acc, DenValueNotDeepErased::den x) {
          return acc + size(a_value, std::move(x));
        },
        UINT64_C(0));
  }
}

DenValueNotDeepErased::den DenValueNotDeepErased::mk(uint64_t n) {
  return crane_deep_box(ListDef::seq(0, n));
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, seq(start + 1, len0));
}
