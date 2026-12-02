#include "reuse_mixed_fields.h"

ReuseMixedFields::payload
ReuseMixedFields::swap_tag_or_id(const ReuseMixedFields::payload &p,
                                 bool do_swap) {
  if (do_swap) {
    if (std::holds_alternative<ReuseMixedFields::payload::AsNat>(p.v())) {
      const auto &[a, b] = std::get<ReuseMixedFields::payload::AsNat>(p.v());
      return payload::aspair(b, a);
    } else {
      const auto &[a, b] = std::get<ReuseMixedFields::payload::AsPair>(p.v());
      return payload::asnat(b, a);
    }
  } else {
    return p;
  }
}
