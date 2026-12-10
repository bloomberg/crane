#include "direct_call_argument_plan.h"

bool DirectCallArgumentPlan::is_small(uint64_t n) { return n <= 4; }

bool DirectCallArgumentPlan::select(bool b, uint64_t n) {
  return is_small(b ? n : n + 1);
}
