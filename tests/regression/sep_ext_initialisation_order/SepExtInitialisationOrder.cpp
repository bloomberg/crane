#include "SepExtInitialisationOrder.h"

#include "SepExtInitOrderLookup.h"

namespace SepExtInitialisationOrder {
const uint64_t answer = SepExtInitOrderLookup::total(UINT64_C(1));

uint64_t on_demand(uint64_t n) {
  return SepExtInitOrderLookup::late_total(n) + answer;
}
} // namespace SepExtInitialisationOrder
