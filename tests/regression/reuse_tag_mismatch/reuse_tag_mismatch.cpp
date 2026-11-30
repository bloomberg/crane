#include "reuse_tag_mismatch.h"

ReuseTagMismatch::direction
ReuseTagMismatch::id_or_flip(const ReuseTagMismatch::direction &d,
                             bool flip_flag) {
  if (flip_flag) {
    if (std::holds_alternative<typename ReuseTagMismatch::direction::GoUp>(
            d.v())) {
      const auto &[a0] =
          std::get<typename ReuseTagMismatch::direction::GoUp>(d.v());
      return direction::godown(a0);
    } else {
      const auto &[a0] =
          std::get<typename ReuseTagMismatch::direction::GoDown>(d.v());
      return direction::goup(a0);
    }
  } else {
    return d;
  }
}
