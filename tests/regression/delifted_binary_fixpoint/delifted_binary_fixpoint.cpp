#include "delifted_binary_fixpoint.h"

bool DeliftedBinaryFixpoint::same(const Positive &a, const Positive &b) {
  const Positive &p = Positive::xo(a);
  const Positive &x = Positive::xo(b);
  // Tail recursion as a loop.
  const Positive *cur_x = &x;
  const Positive *cur_p = &p;
  while (true) {
    if (std::holds_alternative<Positive::XI>(cur_p->v())) {
      const auto &[p_] = std::get<Positive::XI>(cur_p->v());
      if (std::holds_alternative<Positive::XI>(cur_x->v())) {
        const auto &[x_] = std::get<Positive::XI>(cur_x->v());
        cur_x = x_.get();
        cur_p = p_.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Positive::XO>(cur_p->v())) {
      const auto &[p_] = std::get<Positive::XO>(cur_p->v());
      if (std::holds_alternative<Positive::XO>(cur_x->v())) {
        const auto &[x_] = std::get<Positive::XO>(cur_x->v());
        cur_x = x_.get();
        cur_p = p_.get();
      } else {
        return false;
      }
    } else {
      if (std::holds_alternative<Positive::XH>(cur_x->v())) {
        return true;
      } else {
        return false;
      }
    }
  }
}
