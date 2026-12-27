#include "sequential_itree_refuses_interpretation.h"

std::pair<uint64_t, uint64_t> SequentialItreeRefusesInterpretation::direct() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto hc_1 = crane::immortal(hc<std::monostate>(CntE::TICK));
  static const auto hc_2 = crane::immortal(hc<uint64_t>(CntE::RD));
  auto [s, _] = hc_1(UINT64_C(3))();
  return hc_2(s)();
}

std::pair<uint64_t, uint64_t> SequentialItreeRefusesInterpretation::passed() {
  return with_handler(
      []<typename T>(std::type_identity<T>, CntE x) { return hc<T>(x); });
}

uint64_t SequentialItreeRefusesInterpretation::f(uint64_t n) { return n + 1; }

uint64_t SequentialItreeRefusesInterpretation::g(bool b) {
  if (b) {
    return 1;
  }
  return 2;
}

uint64_t SequentialItreeRefusesInterpretation::functions() { return f(4); }
