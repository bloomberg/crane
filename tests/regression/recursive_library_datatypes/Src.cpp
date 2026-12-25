#include "Src.h"

namespace Src {
uint64_t T::get() const {
  const auto &[n] = *this;
  return n;
}
} // namespace Src
