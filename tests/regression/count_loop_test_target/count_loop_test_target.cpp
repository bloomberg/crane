#include "count_loop_test_target.h"

CountLoopTestTarget::instruction
CountLoopTestTarget::count_loop_test(uint64_t loop_addr) {
  return instruction::isz(0, loop_addr);
}

uint64_t
CountLoopTestTarget::target_of(const CountLoopTestTarget::instruction &i) {
  if (std::holds_alternative<CountLoopTestTarget::instruction::NOP>(i.v())) {
    return 0;
  }
  const auto &[_, a] = std::get<CountLoopTestTarget::instruction::ISZ>(i.v());
  return a;
}
