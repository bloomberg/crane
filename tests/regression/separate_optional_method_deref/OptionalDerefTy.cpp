#include "OptionalDerefTy.h"

namespace OptionalDerefTy {
uint64_t D::low() const {
  if (std::holds_alternative<D::E>(this->v())) {
    return 0;
  }
  const auto &[n] = std::get<D::D0>(this->v());
  return n;
}
} // namespace OptionalDerefTy
