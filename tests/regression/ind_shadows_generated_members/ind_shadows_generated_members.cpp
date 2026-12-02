#include "ind_shadows_generated_members.h"

uint64_t IndShadowsGeneratedMembers::depth(
    const IndShadowsGeneratedMembers::variant_t0 &x) {
  if (std::holds_alternative<IndShadowsGeneratedMembers::variant_t0::V_mut>(
          x.v())) {
    const auto &[n] =
        std::get<IndShadowsGeneratedMembers::variant_t0::V_mut>(x.v());
    return n;
  } else {
    const auto &[y] =
        std::get<IndShadowsGeneratedMembers::variant_t0::V_>(x.v());
    return depth(*y) + 1;
  }
}
