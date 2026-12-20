#include "if_scrutinee_partial_closure_typed_fit.h"

uint64_t IfScrutineePartialClosureTypedFit::f(bool b) {
  auto &&_sv = b ? twice<Sum<uint64_t, uint64_t>>(
      []() {
        uint64_t m = 9;
        auto _pa0 = List<Sum<uint64_t, uint64_t>>::nil();
        return [=](Sum<uint64_t, uint64_t> _x0) -> Sum<uint64_t, uint64_t> {
          return nth_or<Sum<uint64_t, uint64_t>>(_pa0, m, std::move(_x0));
        };
      }(),
      Sum<uint64_t, uint64_t>::inl(0)) : Sum<uint64_t, uint64_t>::inr(0);
  if (std::holds_alternative<Sum<uint64_t, uint64_t>::Inl>(_sv.v())) {
    return 1;
  } else {
    return 2;
  }
}
