#include "steps_counter_unroll.h"

StepsCounterUnroll::state
StepsCounterUnroll::step(const StepsCounterUnroll::state &s) {
  uint64_t add1 = s.pc + 1;
  return state{add1 % 4096};
}

StepsCounterUnroll::state
StepsCounterUnroll::steps(uint64_t n, StepsCounterUnroll::state s) {
  if (n == 0) {
    return s;
  }
  uint64_t n_ = n - 1;
  return steps(n_, step(s));
}
