#include "eta_match_returns_fun.h"

uint64_t EtaMatchReturnsFun::lookup(
    const List<std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>> &l,
    uint64_t k, uint64_t x) {
  if (std::holds_alternative<
          List<std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>>::Nil>(l.v())) {
    return x;
  } else {
    const auto &[p, r] = std::get<
        List<std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>>::Cons>(l.v());
    return p.first == k ? p.second(x) : lookup(*r, k, x);
  }
}
