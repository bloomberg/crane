#include "fix_closure_branch_occurrence_anomaly.h"

List<uint64_t> FixClosureBranchOccurrenceAnomaly::f(
    const FixClosureBranchOccurrenceAnomaly::e &t0, uint64_t z, uint64_t x) {
  if (std::holds_alternative<FixClosureBranchOccurrenceAnomaly::e::A>(t0.v())) {
    const auto &[n] = std::get<FixClosureBranchOccurrenceAnomaly::e::A>(t0.v());
    return n == 0 ? List<uint64_t>::cons(n, List<uint64_t>::nil())
                  : List<uint64_t>::cons(n, List<uint64_t>::nil());
  } else if (std::holds_alternative<FixClosureBranchOccurrenceAnomaly::e::B>(
                 t0.v())) {
    const auto &[u] = std::get<FixClosureBranchOccurrenceAnomaly::e::B>(t0.v());
    return f(*u, z, x);
  } else {
    return List<uint64_t>::nil();
  }
}
