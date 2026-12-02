#include "erased_enum_switch.h"

Nat ErasedEnumSwitch::run(const ErasedEnumSwitch::dep &d) {
  const auto &[x, f] = d;
  return f(x);
}
