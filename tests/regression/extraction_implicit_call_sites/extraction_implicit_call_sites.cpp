#include "extraction_implicit_call_sites.h"

uint64_t ExtractionImplicitCallSites::count(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, t] = std::get<List<uint64_t>::Cons>(l.v());
    return count(*t) + 1;
  }
}
