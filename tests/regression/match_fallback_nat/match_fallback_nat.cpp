#include "match_fallback_nat.h"

uint64_t MatchFallbackNat::fallback(const MatchFallbackNat::maybe_nat &x) {
  if (std::holds_alternative<MatchFallbackNat::maybe_nat::NoneNat>(x.v())) {
    return 0;
  }
  const auto &[n] = std::get<MatchFallbackNat::maybe_nat::SomeNat>(x.v());
  return n;
}
