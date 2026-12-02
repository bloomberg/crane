#include "missing_inductive_pos_mask.h"

Positive Coq_Pos::pred_double(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return Positive::xi(Positive::xo(crane::shared_child(p)));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xi(pred_double(*p));
  } else {
    return Positive::xh();
  }
}

Coq_Pos::mask Coq_Pos::succ_double_mask(const Coq_Pos::mask &x) {
  if (std::holds_alternative<Coq_Pos::mask::IsNul>(x.v())) {
    return mask::ispos(Positive::xh());
  } else if (std::holds_alternative<Coq_Pos::mask::IsPos>(x.v())) {
    const auto &[p] = std::get<Coq_Pos::mask::IsPos>(x.v());
    return mask::ispos(Positive::xi(p));
  } else {
    return mask::isneg();
  }
}

Coq_Pos::mask Coq_Pos::double_mask(const Coq_Pos::mask &x) {
  if (std::holds_alternative<Coq_Pos::mask::IsNul>(x.v())) {
    return mask::isnul();
  } else if (std::holds_alternative<Coq_Pos::mask::IsPos>(x.v())) {
    const auto &[p] = std::get<Coq_Pos::mask::IsPos>(x.v());
    return mask::ispos(Positive::xo(p));
  } else {
    return mask::isneg();
  }
}

Coq_Pos::mask Coq_Pos::double_pred_mask(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return mask::ispos(Positive::xo(Positive::xo(crane::shared_child(p))));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return mask::ispos(Positive::xo(pred_double(*p)));
  } else {
    return mask::isnul();
  }
}

Coq_Pos::mask Coq_Pos::sub_mask(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return double_mask(sub_mask(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return succ_double_mask(sub_mask(*p, *q));
    } else {
      return mask::ispos(Positive::xo(crane::shared_child(p)));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return succ_double_mask(sub_mask_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return double_mask(sub_mask(*p, *q));
    } else {
      return mask::ispos(pred_double(*p));
    }
  } else {
    if (std::holds_alternative<Positive::XH>(y.v())) {
      return mask::isnul();
    } else {
      return mask::isneg();
    }
  }
}

Coq_Pos::mask Coq_Pos::sub_mask_carry(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return succ_double_mask(sub_mask_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return double_mask(sub_mask(*p, *q));
    } else {
      return mask::ispos(pred_double(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return double_mask(sub_mask_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return succ_double_mask(sub_mask_carry(*p, *q));
    } else {
      return double_pred_mask(*p);
    }
  } else {
    return mask::isneg();
  }
}

Coq_Pos::mask MissingInductivePosMask::f(const Positive &x, const Positive &y) {
  return Coq_Pos::sub_mask(x, y);
}
