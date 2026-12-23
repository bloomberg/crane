#include "gadt_action_answering_unit_and_nat.h"

uint64_t GadtActionAnsweringUnitAndNat::t() {
  run<std::monostate>(op::say("a"));
  return run<uint64_t>(op::next(UINT64_C(3)));
}
