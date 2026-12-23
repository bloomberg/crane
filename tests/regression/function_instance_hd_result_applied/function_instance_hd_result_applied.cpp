#include "function_instance_hd_result_applied.h"

bool FunctionInstanceHdResultApplied::g(
    const List<
        crane::fn<bool(crane::fn<bool(crane::fn<bool(uint64_t)>, uint64_t)>,
                       crane::fn<bool(uint64_t)>, uint64_t)>> &l,
    bool b, uint64_t d) {
  return h<crane::fn<bool(crane::fn<bool(crane::fn<bool(uint64_t)>, uint64_t)>,
                          crane::fn<bool(uint64_t)>, uint64_t)>>(
      l,
      [](const crane::fn<bool(crane::fn<bool(uint64_t)>, uint64_t)> &y,
         const crane::fn<bool(uint64_t)> &x, uint64_t x0) { return y(x, x0); })(
      [](const crane::fn<bool(uint64_t)> &y, uint64_t x) { return y(x); },
      [=](uint64_t) { return b; },
      d);
}
