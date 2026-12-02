#include "absurd_under_proof_binder.h"

uint64_t AbsurdUnderProofBinder::hd(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return app<uint64_t>(
        0, 0, ([]() -> uint64_t { throw std::logic_error("absurd case"); })());
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
    return x;
  }
}
