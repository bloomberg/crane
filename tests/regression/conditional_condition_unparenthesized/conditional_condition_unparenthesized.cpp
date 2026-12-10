#include "conditional_condition_unparenthesized.h"

std::optional<uint64_t> ConditionalConditionUnparenthesized::f(bool b, bool c) {
  return (b ? c : false) ? std::make_optional<uint64_t>(UINT64_C(3))
                         : std::make_optional<uint64_t>(UINT64_C(4));
}

std::optional<std::optional<uint64_t>>
ConditionalConditionUnparenthesized::g(bool b) {
  return (b ? true : b)
      ? std::make_optional<std::optional<uint64_t>>(
            std::make_optional<uint64_t>(UINT64_C(0)))
      : std::make_optional<std::optional<uint64_t>>(std::optional<uint64_t>());
}
