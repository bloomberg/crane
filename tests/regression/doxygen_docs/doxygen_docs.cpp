#include "doxygen_docs.h"

uint64_t DoxygenDocs::area(const DoxygenDocs::shape &s) {
  if (std::holds_alternative<typename DoxygenDocs::shape::Circle>(s.v())) {
    const auto &[r0] = std::get<typename DoxygenDocs::shape::Circle>(s.v());
    return 3 * r0 * r0;
  } else {
    const auto &[w0, h0] = std::get<typename DoxygenDocs::shape::Rect>(s.v());
    return w0 * h0;
  }
}

uint64_t DoxygenDocs::Small::scale(uint64_t n) { return n / 2; }

uint64_t DoxygenDocs::Large::scale(uint64_t n) { return 2 * n; }

uint64_t DoxygenDocs::NatScalable::scale(uint64_t x0_) {
  return Large::scale(x0_);
}
