#include "delifted_binary_fixpoint.h"

bool DeliftedBinaryFixpoint::same(const Positive &a, const Positive &b) {
  const Positive &_lc1_p = Positive::xo(a);
  const Positive &_lc1_x = Positive::xo(b);
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  const Positive *_lc1_loop_x = &_lc1_x;
  const Positive *_lc1_loop_p = &_lc1_p;
  while (true) {
    if (std::holds_alternative<typename Positive::XI>(_lc1_loop_p->v())) {
      const auto &[a0] = std::get<typename Positive::XI>(_lc1_loop_p->v());
      if (std::holds_alternative<typename Positive::XI>(_lc1_loop_x->v())) {
        const auto &[a00] = std::get<typename Positive::XI>(_lc1_loop_x->v());
        _lc1_loop_x = crane_raw(a00);
        _lc1_loop_p = crane_raw(a0);
      } else {
        return false;
      }
    } else if (std::holds_alternative<typename Positive::XO>(_lc1_loop_p->v())) {
      const auto &[a0] = std::get<typename Positive::XO>(_lc1_loop_p->v());
      if (std::holds_alternative<typename Positive::XO>(_lc1_loop_x->v())) {
        const auto &[a00] = std::get<typename Positive::XO>(_lc1_loop_x->v());
        _lc1_loop_x = crane_raw(a00);
        _lc1_loop_p = crane_raw(a0);
      } else {
        return false;
      }
    } else {
      if (std::holds_alternative<typename Positive::XH>(_lc1_loop_x->v())) {
        return true;
      } else {
        return false;
      }
    }
  }
}
