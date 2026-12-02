#include "rc_assign_from_own_child.h"

uint64_t RcAssignFromOwnChild::total(const RcAssignFromOwnChild::chain &c) {
  if (std::holds_alternative<RcAssignFromOwnChild::chain::Last>(c.v())) {
    const auto &[n] = std::get<RcAssignFromOwnChild::chain::Last>(c.v());
    return n;
  } else {
    const auto &[n, rest] = std::get<RcAssignFromOwnChild::chain::Link>(c.v());
    return n + total(*rest);
  }
}
