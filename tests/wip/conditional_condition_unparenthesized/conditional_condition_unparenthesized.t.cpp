#include <conditional_condition_unparenthesized.h>

#include <cassert>

int main() {
  using M = ConditionalConditionUnparenthesized;
  assert(M::f(true, true) == std::optional<uint64_t>(3u));
  assert(M::f(true, false) == std::optional<uint64_t>(4u));
  assert(M::f(false, true) == std::optional<uint64_t>(4u));
  auto r = M::g(true);
  assert(r.has_value() && r->has_value() && **r == 0u);
  return 0;
}
