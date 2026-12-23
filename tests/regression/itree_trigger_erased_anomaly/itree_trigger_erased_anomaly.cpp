#include "itree_trigger_erased_anomaly.h"

uint64_t ItreeTriggerErasedAnomaly::t() {
  std::cout << std::string("a") << '\n';
  return 1;
}

uint64_t ItreeTriggerErasedAnomaly::count(uint64_t n) {
  return crane::rec<uint64_t, uint64_t>(
      [](uint64_t n0) -> uint64_t {
        if (n0 == 0) {
          return 1;
        }
        uint64_t k = n0 - 1;
        uint64_t x = crane::rec_call<uint64_t, uint64_t>(k);
        return x + 1;
      },
      n);
}

uint64_t ItreeTriggerErasedAnomaly::t_rec() { return count(3); }
