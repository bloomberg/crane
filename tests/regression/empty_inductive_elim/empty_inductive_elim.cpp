#include "empty_inductive_elim.h"

uint64_t EmptyInductiveElim::absurd() { throw std::logic_error("absurd case"); }

uint64_t EmptyInductiveElim::g(const std::optional<crane::obj> &o) {
  if (o.has_value()) {
    const crane::obj &_x = *o;
    return absurd();
  } else {
    return 0;
  }
}
