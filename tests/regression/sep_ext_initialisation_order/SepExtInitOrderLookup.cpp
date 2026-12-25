#include "SepExtInitOrderLookup.h"
#include <variant>

#include "Datatypes.h"
#include "SepExtInitOrderTable.h"

namespace SepExtInitOrderLookup {
uint64_t sum(const Datatypes::List<uint64_t> &l, uint64_t n) {
  if (std::holds_alternative<Datatypes::List<uint64_t>::Nil>(l.v())) {
    return n;
  }
  const auto &[x, l_] = std::get<Datatypes::List<uint64_t>::Cons>(l.v());
  return sum(*l_, x + n);
}

uint64_t total(uint64_t n) { return sum(SepExtInitOrderTable::table, n); }

uint64_t late_total(uint64_t n) { return sum(SepExtInitOrderTable::late, n); }
} // namespace SepExtInitOrderLookup
