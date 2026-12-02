#include "reuse_tag_mismatch.h"

ReuseTagMismatch::direction
ReuseTagMismatch::id_or_flip(const ReuseTagMismatch::direction &d,
                             bool flip_flag) {
  if (flip_flag) {
    if (std::holds_alternative<ReuseTagMismatch::direction::GoUp>(d.v())) {
      const auto &[n] = std::get<ReuseTagMismatch::direction::GoUp>(d.v());
      return direction::godown(n);
    } else {
      const auto &[n] = std::get<ReuseTagMismatch::direction::GoDown>(d.v());
      return direction::goup(n);
    }
  } else {
    return d;
  }
}
