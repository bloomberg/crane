#include "eta_closure_fixpoint.h"

uint64_t EtaClosureFixpoint::adder(uint64_t n, uint64_t k) {
  if (n <= 0) {
    return k;
  }
  uint64_t j = n - 1;
  return (adder(j, k) + 1);
}

uint64_t EtaClosureFixpoint::run(uint64_t k) {
  return List<uint64_t>::cons(
      UINT64_C(1),
      List<uint64_t>::cons(
          UINT64_C(2),
          List<uint64_t>::cons(UINT64_C(3),
                               List<uint64_t>::nil())))
             .template map<crane::fn<uint64_t(uint64_t)>>([](uint64_t _ec0) {
    return [=](uint64_t _ec1) { return adder(_ec0, _ec1); };
  })
             .template fold_left<uint64_t>(
      [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &f) { return f(a); },
      k);
}
