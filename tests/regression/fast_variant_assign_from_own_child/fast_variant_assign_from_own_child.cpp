#include "fast_variant_assign_from_own_child.h"

uint64_t FastVariantAssignFromOwnChild::total(
    const FastVariantAssignFromOwnChild::chain &c) {
  if (crane::holds_alternative<FastVariantAssignFromOwnChild::chain::Last>(
          c.v())) {
    const auto &[n] =
        crane::get<FastVariantAssignFromOwnChild::chain::Last>(c.v());
    return n;
  } else {
    const auto &[n, rest] =
        crane::get<FastVariantAssignFromOwnChild::chain::Link>(c.v());
    return n + total(*rest);
  }
}
