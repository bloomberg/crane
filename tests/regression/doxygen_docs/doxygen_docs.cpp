#include "doxygen_docs.h"

uint64_t DoxygenDocs::area(const DoxygenDocs::shape &s) {
  if (std::holds_alternative<DoxygenDocs::shape::Circle>(s.v())) {
    const auto &[r] = std::get<DoxygenDocs::shape::Circle>(s.v());
    return 3 * r * r;
  } else {
    const auto &[w, h] = std::get<DoxygenDocs::shape::Rect>(s.v());
    return w * h;
  }
}

uint64_t DoxygenDocs::Small::scale(uint64_t n) { return n / 2; }

uint64_t DoxygenDocs::Large::scale(uint64_t n) { return 2 * n; }

uint64_t DoxygenDocs::NatScalable::scale(uint64_t n) { return Large::scale(n); }
