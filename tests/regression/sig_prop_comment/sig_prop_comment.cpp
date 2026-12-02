#include "sig_prop_comment.h"

uint64_t SigSubset::head(const SigSubset::lst &p) {
  // Precondition: match l with
  // | SigSubset.nil => False
  // | SigSubset.cons _ _ => True
  // end
  if (std::holds_alternative<SigSubset::lst::Nil>(p.v())) {
    throw std::logic_error("absurd case");
  } else {
    const auto &[x, _] = std::get<SigSubset::lst::Cons>(p.v());
    return x;
  }
}
