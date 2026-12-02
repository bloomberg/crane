#include "same_named_file_modules.h"

Uint Little::double_(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::nil();
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d0(double_(*d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d2(double_(*d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d4(double_(*d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d6(double_(*d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d8(double_(*d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::d0(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::d2(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::d4(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d6(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::d8(succ_double(*d0));
  }
}

Uint Little::succ_double(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::d1(Uint::nil());
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d1(double_(*d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d3(double_(*d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d5(double_(*d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d7(double_(*d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d9(double_(*d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::d1(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::d3(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::d5(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d7(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::d9(succ_double(*d0));
  }
}

Uint0 Coq_Little::double_(const Uint0 &d) {
  if (std::holds_alternative<Uint0::Nil0>(d.v())) {
    return Uint0::nil0();
  } else if (std::holds_alternative<Uint0::D10>(d.v())) {
    const auto &[d0] = std::get<Uint0::D10>(d.v());
    return Uint0::d10(double_(*d0));
  } else if (std::holds_alternative<Uint0::D11>(d.v())) {
    const auto &[d0] = std::get<Uint0::D11>(d.v());
    return Uint0::d12(double_(*d0));
  } else if (std::holds_alternative<Uint0::D12>(d.v())) {
    const auto &[d0] = std::get<Uint0::D12>(d.v());
    return Uint0::d14(double_(*d0));
  } else if (std::holds_alternative<Uint0::D13>(d.v())) {
    const auto &[d0] = std::get<Uint0::D13>(d.v());
    return Uint0::d16(double_(*d0));
  } else if (std::holds_alternative<Uint0::D14>(d.v())) {
    const auto &[d0] = std::get<Uint0::D14>(d.v());
    return Uint0::d18(double_(*d0));
  } else if (std::holds_alternative<Uint0::D15>(d.v())) {
    const auto &[d0] = std::get<Uint0::D15>(d.v());
    return Uint0::da(double_(*d0));
  } else if (std::holds_alternative<Uint0::D16>(d.v())) {
    const auto &[d0] = std::get<Uint0::D16>(d.v());
    return Uint0::dc(double_(*d0));
  } else if (std::holds_alternative<Uint0::D17>(d.v())) {
    const auto &[d0] = std::get<Uint0::D17>(d.v());
    return Uint0::de(double_(*d0));
  } else if (std::holds_alternative<Uint0::D18>(d.v())) {
    const auto &[d0] = std::get<Uint0::D18>(d.v());
    return Uint0::d10(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::D19>(d.v())) {
    const auto &[d0] = std::get<Uint0::D19>(d.v());
    return Uint0::d12(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Da>(d.v())) {
    const auto &[d0] = std::get<Uint0::Da>(d.v());
    return Uint0::d14(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Db>(d.v())) {
    const auto &[d0] = std::get<Uint0::Db>(d.v());
    return Uint0::d16(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dc>(d.v());
    return Uint0::d18(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dd>(d.v());
    return Uint0::da(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::De>(d.v())) {
    const auto &[d0] = std::get<Uint0::De>(d.v());
    return Uint0::dc(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint0::Df>(d.v());
    return Uint0::de(succ_double(*d0));
  }
}

Uint0 Coq_Little::succ_double(const Uint0 &d) {
  if (std::holds_alternative<Uint0::Nil0>(d.v())) {
    return Uint0::d11(Uint0::nil0());
  } else if (std::holds_alternative<Uint0::D10>(d.v())) {
    const auto &[d0] = std::get<Uint0::D10>(d.v());
    return Uint0::d11(double_(*d0));
  } else if (std::holds_alternative<Uint0::D11>(d.v())) {
    const auto &[d0] = std::get<Uint0::D11>(d.v());
    return Uint0::d13(double_(*d0));
  } else if (std::holds_alternative<Uint0::D12>(d.v())) {
    const auto &[d0] = std::get<Uint0::D12>(d.v());
    return Uint0::d15(double_(*d0));
  } else if (std::holds_alternative<Uint0::D13>(d.v())) {
    const auto &[d0] = std::get<Uint0::D13>(d.v());
    return Uint0::d17(double_(*d0));
  } else if (std::holds_alternative<Uint0::D14>(d.v())) {
    const auto &[d0] = std::get<Uint0::D14>(d.v());
    return Uint0::d19(double_(*d0));
  } else if (std::holds_alternative<Uint0::D15>(d.v())) {
    const auto &[d0] = std::get<Uint0::D15>(d.v());
    return Uint0::db(double_(*d0));
  } else if (std::holds_alternative<Uint0::D16>(d.v())) {
    const auto &[d0] = std::get<Uint0::D16>(d.v());
    return Uint0::dd(double_(*d0));
  } else if (std::holds_alternative<Uint0::D17>(d.v())) {
    const auto &[d0] = std::get<Uint0::D17>(d.v());
    return Uint0::df(double_(*d0));
  } else if (std::holds_alternative<Uint0::D18>(d.v())) {
    const auto &[d0] = std::get<Uint0::D18>(d.v());
    return Uint0::d11(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::D19>(d.v())) {
    const auto &[d0] = std::get<Uint0::D19>(d.v());
    return Uint0::d13(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Da>(d.v())) {
    const auto &[d0] = std::get<Uint0::Da>(d.v());
    return Uint0::d15(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Db>(d.v())) {
    const auto &[d0] = std::get<Uint0::Db>(d.v());
    return Uint0::d17(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dc>(d.v());
    return Uint0::d19(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dd>(d.v());
    return Uint0::db(succ_double(*d0));
  } else if (std::holds_alternative<Uint0::De>(d.v())) {
    const auto &[d0] = std::get<Uint0::De>(d.v());
    return Uint0::dd(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint0::Df>(d.v());
    return Uint0::df(succ_double(*d0));
  }
}

Positive Coq_Pos::succ(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return Positive::xo(succ(*p));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xi(crane::shared_child(p));
  } else {
    return Positive::xo(Positive::xh());
  }
}

Positive Coq_Pos::add(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(add(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(add(*p, *q));
    } else {
      return Positive::xi(crane::shared_child(p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(succ(*q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(crane::shared_child(q));
    } else {
      return Positive::xo(Positive::xh());
    }
  }
}

Positive Coq_Pos::add_carry(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else {
      return Positive::xi(succ(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(succ(*q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(succ(*q));
    } else {
      return Positive::xi(Positive::xh());
    }
  }
}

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

N Coq_Pos::pred_N(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return N::npos(Positive::xo(crane::shared_child(p)));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return N::npos(pred_double(*p));
  } else {
    return N::n0();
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
      return sub_mask(*p, *q).double_mask();
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return sub_mask(*p, *q).succ_double_mask();
    } else {
      return mask::ispos(Positive::xo(crane::shared_child(p)));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return sub_mask_carry(*p, *q).succ_double_mask();
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return sub_mask(*p, *q).double_mask();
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
      return sub_mask_carry(*p, *q).succ_double_mask();
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return sub_mask(*p, *q).double_mask();
    } else {
      return mask::ispos(pred_double(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return sub_mask_carry(*p, *q).double_mask();
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return sub_mask_carry(*p, *q).succ_double_mask();
    } else {
      return double_pred_mask(*p);
    }
  } else {
    return mask::isneg();
  }
}

Positive Coq_Pos::sub(const Positive &x, const Positive &y) {
  auto &&_sv = sub_mask(x, y);
  if (std::holds_alternative<Coq_Pos::mask::IsPos>(_sv.v())) {
    const auto &[z] = std::get<Coq_Pos::mask::IsPos>(_sv.v());
    return z;
  } else {
    return Positive::xh();
  }
}

Positive Coq_Pos::mul(const Positive &x, Positive y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return add(y, Positive::xo(mul(*p, y)));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xo(mul(*p, std::move(y)));
  } else {
    return y;
  }
}

Positive Coq_Pos::div2(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return *p0;
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return *p0;
  } else {
    return Positive::xh();
  }
}

Positive Coq_Pos::div2_up(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return succ(*p0);
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return *p0;
  } else {
    return Positive::xh();
  }
}

Comparison Coq_Pos::compare_cont(Comparison r, const Positive &x,
                                 const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return compare_cont(r, *p, *q);
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return compare_cont(Comparison::GT, *p, *q);
    } else {
      return Comparison::GT;
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return compare_cont(Comparison::LT, *p, *q);
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return compare_cont(r, *p, *q);
    } else {
      return Comparison::GT;
    }
  } else {
    if (std::holds_alternative<Positive::XH>(y.v())) {
      return r;
    } else {
      return Comparison::LT;
    }
  }
}

Comparison Coq_Pos::compare(const Positive &x, const Positive &y) {
  return compare_cont(Comparison::EQ, x, y);
}

bool Coq_Pos::eqb(const Positive &p, const Positive &q) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return eqb(*p0, *q0);
    } else {
      return false;
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return eqb(*p0, *q0);
    } else {
      return false;
    }
  } else {
    if (std::holds_alternative<Positive::XH>(q.v())) {
      return true;
    } else {
      return false;
    }
  }
}

bool Coq_Pos::leb(const Positive &x, const Positive &y) {
  switch (compare(x, y)) {
  case Comparison::GT: {
    return false;
  }
  default: {
    return true;
  }
  }
}

std::pair<Positive, Coq_Pos::mask> Coq_Pos::sqrtrem(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    const Positive &p0_value = *p0;
    if (std::holds_alternative<Positive::XI>(p0_value.v())) {
      const auto &[p1] = std::get<Positive::XI>(p0_value.v());
      const Positive &p1_value = *p1;
      return sqrtrem_step(
          [](const Positive &x) { return Positive::xi(x); },
          [](const Positive &x) { return Positive::xi(x); },
          sqrtrem(p1_value));
    } else if (std::holds_alternative<Positive::XO>(p0_value.v())) {
      const auto &[p1] = std::get<Positive::XO>(p0_value.v());
      const Positive &p1_value = *p1;
      return sqrtrem_step(
          [](const Positive &x) { return Positive::xo(x); },
          [](const Positive &x) { return Positive::xi(x); },
          sqrtrem(p1_value));
    } else {
      return std::make_pair(Positive::xh(),
                            mask::ispos(Positive::xo(Positive::xh())));
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    const Positive &p0_value = *p0;
    if (std::holds_alternative<Positive::XI>(p0_value.v())) {
      const auto &[p1] = std::get<Positive::XI>(p0_value.v());
      const Positive &p1_value = *p1;
      return sqrtrem_step(
          [](const Positive &x) { return Positive::xi(x); },
          [](const Positive &x) { return Positive::xo(x); },
          sqrtrem(p1_value));
    } else if (std::holds_alternative<Positive::XO>(p0_value.v())) {
      const auto &[p1] = std::get<Positive::XO>(p0_value.v());
      const Positive &p1_value = *p1;
      return sqrtrem_step(
          [](const Positive &x) { return Positive::xo(x); },
          [](const Positive &x) { return Positive::xo(x); },
          sqrtrem(p1_value));
    } else {
      return std::make_pair(Positive::xh(), mask::ispos(Positive::xh()));
    }
  } else {
    return std::make_pair(Positive::xh(), mask::isnul());
  }
}

Positive Coq_Pos::sqrt(const Positive &p) { return sqrtrem(p).first; }

N Coq_Pos::Nsucc_double(const N &x) {
  if (std::holds_alternative<N::N0>(x.v())) {
    return N::npos(Positive::xh());
  } else {
    const auto &[p] = std::get<N::Npos>(x.v());
    return N::npos(Positive::xi(p));
  }
}

N Coq_Pos::Ndouble(const N &n) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return N::n0();
  } else {
    const auto &[p] = std::get<N::Npos>(n.v());
    return N::npos(Positive::xo(p));
  }
}

Positive Coq_Pos::lor(const Positive &p, const Positive &q) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Positive::xi(lor(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Positive::xi(lor(*p0, *q0));
    } else {
      return p;
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Positive::xi(lor(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Positive::xo(lor(*p0, *q0));
    } else {
      return Positive::xi(crane::shared_child(p0));
    }
  } else {
    if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Positive::xi(crane::shared_child(q0));
    } else {
      return q;
    }
  }
}

N Coq_Pos::land(const Positive &p, const Positive &q) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Nsucc_double(land(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Ndouble(land(*p0, *q0));
    } else {
      return N::npos(Positive::xh());
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Ndouble(land(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Ndouble(land(*p0, *q0));
    } else {
      return N::n0();
    }
  } else {
    if (std::holds_alternative<Positive::XO>(q.v())) {
      return N::n0();
    } else {
      return N::npos(Positive::xh());
    }
  }
}

N Coq_Pos::ldiff(const Positive &p, const Positive &q) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Ndouble(ldiff(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Nsucc_double(ldiff(*p0, *q0));
    } else {
      return N::npos(Positive::xo(crane::shared_child(p0)));
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Ndouble(ldiff(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Ndouble(ldiff(*p0, *q0));
    } else {
      return N::npos(p);
    }
  } else {
    if (std::holds_alternative<Positive::XO>(q.v())) {
      return N::npos(Positive::xh());
    } else {
      return N::n0();
    }
  }
}

N Coq_Pos::lxor(const Positive &p, const Positive &q) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Ndouble(lxor(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Nsucc_double(lxor(*p0, *q0));
    } else {
      return N::npos(Positive::xo(crane::shared_child(p0)));
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return Nsucc_double(lxor(*p0, *q0));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return Ndouble(lxor(*p0, *q0));
    } else {
      return N::npos(Positive::xi(crane::shared_child(p0)));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return N::npos(Positive::xo(crane::shared_child(q0)));
    } else if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return N::npos(Positive::xi(crane::shared_child(q0)));
    } else {
      return N::n0();
    }
  }
}

uint64_t Coq_Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

Positive Coq_Pos::of_succ_nat(uint64_t n) {
  if (n == 0) {
    return Positive::xh();
  }
  uint64_t x = n - 1;
  return succ(of_succ_nat(x));
}

Positive Coq_Pos::pred(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return Positive::xo(crane::shared_child(p));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return pred_double(*p);
  } else {
    return Positive::xh();
  }
}

Positive Coq_Pos::pow(const Positive &x, const Positive &x0) {
  return iter<Positive>(
      [=, x = x](Positive _x0) -> Positive { return mul(x, _x0); },
      Positive::xh(),
      x0);
}

Positive Coq_Pos::square(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return Positive::xi(Positive::xo(add(square(*p0), *p0)));
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return Positive::xo(Positive::xo(square(*p0)));
  } else {
    return Positive::xh();
  }
}

uint64_t Coq_Pos::size_nat(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return size_nat(*p0) + 1;
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return size_nat(*p0) + 1;
  } else {
    return 1;
  }
}

Positive Coq_Pos::size(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return succ(size(*p0));
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return succ(size(*p0));
  } else {
    return Positive::xh();
  }
}

Positive Coq_Pos::min(Positive p, Positive p_) {
  switch (compare(p, p_)) {
  case Comparison::GT: {
    return p_;
  }
  default: {
    return p;
  }
  }
}

Positive Coq_Pos::max(Positive p, Positive p_) {
  switch (compare(p, p_)) {
  case Comparison::GT: {
    return p;
  }
  default: {
    return p_;
  }
  }
}

bool Coq_Pos::ltb(const Positive &x, const Positive &y) {
  switch (compare(x, y)) {
  case Comparison::LT: {
    return true;
  }
  default: {
    return false;
  }
  }
}

Positive Coq_Pos::gcdn(uint64_t n, const Positive &a, const Positive &b) {
  if (n == 0) {
    return Positive::xh();
  }
  uint64_t n0 = n - 1;
  if (std::holds_alternative<Positive::XI>(a.v())) {
    const auto &[a_] = std::get<Positive::XI>(a.v());
    if (std::holds_alternative<Positive::XI>(b.v())) {
      const auto &[b_] = std::get<Positive::XI>(b.v());
      switch (compare(*a_, *b_)) {
      case Comparison::EQ: {
        return a;
      }
      case Comparison::LT: {
        return gcdn(n0, sub(*b_, *a_), a);
      }
      case Comparison::GT: {
        return gcdn(n0, sub(*a_, *b_), b);
      }
      default:
        std::unreachable();
      }
    } else if (std::holds_alternative<Positive::XO>(b.v())) {
      const auto &[b0] = std::get<Positive::XO>(b.v());
      return gcdn(n0, a, *b0);
    } else {
      return Positive::xh();
    }
  } else if (std::holds_alternative<Positive::XO>(a.v())) {
    const auto &[a0] = std::get<Positive::XO>(a.v());
    if (std::holds_alternative<Positive::XI>(b.v())) {
      return gcdn(n0, *a0, b);
    } else if (std::holds_alternative<Positive::XO>(b.v())) {
      const auto &[b0] = std::get<Positive::XO>(b.v());
      return Positive::xo(gcdn(n0, *a0, *b0));
    } else {
      return Positive::xh();
    }
  } else {
    return Positive::xh();
  }
}

Positive Coq_Pos::gcd(const Positive &a, const Positive &b) {
  return gcdn(size_nat(a) + size_nat(b), a, b);
}

std::pair<Positive, std::pair<Positive, Positive>>
Coq_Pos::ggcdn(uint64_t n, const Positive &a, const Positive &b) {
  if (n == 0) {
    return std::make_pair(Positive::xh(), std::make_pair(a, b));
  }
  uint64_t n0 = n - 1;
  if (std::holds_alternative<Positive::XI>(a.v())) {
    const auto &[a_] = std::get<Positive::XI>(a.v());
    if (std::holds_alternative<Positive::XI>(b.v())) {
      const auto &[b_] = std::get<Positive::XI>(b.v());
      switch (compare(*a_, *b_)) {
      case Comparison::EQ: {
        return std::make_pair(a,
                              std::make_pair(Positive::xh(), Positive::xh()));
      }
      case Comparison::LT: {
        auto [g, p] = ggcdn(n0, sub(*b_, *a_), a);
        auto [ba, aa] = std::move(p);
        return std::make_pair(
            std::move(g),
            std::make_pair(aa, add(aa, Positive::xo(std::move(ba)))));
        break;
      }
      case Comparison::GT: {
        auto [g, p] = ggcdn(n0, sub(*a_, *b_), b);
        auto [ab, bb] = std::move(p);
        return std::make_pair(
            std::move(g),
            std::make_pair(add(bb, Positive::xo(std::move(ab))), bb));
        break;
      }
      default:
        std::unreachable();
      }
    } else if (std::holds_alternative<Positive::XO>(b.v())) {
      const auto &[b0] = std::get<Positive::XO>(b.v());
      auto [g, p] = ggcdn(n0, a, *b0);
      auto [aa, bb] = std::move(p);
      return std::make_pair(
          std::move(g),
          std::make_pair(std::move(aa), Positive::xo(std::move(bb))));
    } else {
      return std::make_pair(Positive::xh(), std::make_pair(a, Positive::xh()));
    }
  } else if (std::holds_alternative<Positive::XO>(a.v())) {
    const auto &[a0] = std::get<Positive::XO>(a.v());
    if (std::holds_alternative<Positive::XI>(b.v())) {
      auto [g, p] = ggcdn(n0, *a0, b);
      auto [aa, bb] = std::move(p);
      return std::make_pair(
          std::move(g),
          std::make_pair(Positive::xo(std::move(aa)), std::move(bb)));
    } else if (std::holds_alternative<Positive::XO>(b.v())) {
      const auto &[b0] = std::get<Positive::XO>(b.v());
      auto [g, p] = ggcdn(n0, *a0, *b0);
      return std::make_pair(Positive::xo(std::move(g)), std::move(p));
    } else {
      return std::make_pair(Positive::xh(), std::make_pair(a, Positive::xh()));
    }
  } else {
    return std::make_pair(Positive::xh(), std::make_pair(Positive::xh(), b));
  }
}

std::pair<Positive, std::pair<Positive, Positive>>
Coq_Pos::ggcd(const Positive &a, const Positive &b) {
  return ggcdn(size_nat(a) + size_nat(b), a, b);
}

Positive Coq_Pos::shiftl_nat(Positive p, uint64_t n) {
  if (n == 0) {
    return p;
  }
  uint64_t n0 = n - 1;
  return Positive::xo(shiftl_nat(std::move(p), n0));
}

Positive Coq_Pos::shiftr_nat(Positive p, uint64_t n) {
  if (n == 0) {
    return p;
  }
  uint64_t n0 = n - 1;
  return div2(shiftr_nat(std::move(p), n0));
}

Positive Coq_Pos::shiftl(Positive p, const N &n) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return p;
  } else {
    const auto &[n0] = std::get<N::Npos>(n.v());
    return iter<Positive>(
        [](const Positive &x) { return Positive::xo(x); },
        p,
        n0);
  }
}

Positive Coq_Pos::shiftr(Positive p, const N &n) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return p;
  } else {
    const auto &[n0] = std::get<N::Npos>(n.v());
    return iter<Positive>(div2, p, n0);
  }
}

bool Coq_Pos::testbit_nat(const Positive &p, uint64_t n) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (n == 0) {
      return true;
    } else {
      uint64_t n_ = n - 1;
      return testbit_nat(*p0, n_);
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (n == 0) {
      return false;
    } else {
      uint64_t n_ = n - 1;
      return testbit_nat(*p0, n_);
    }
  } else {
    if (n == 0) {
      return true;
    }
    return false;
  }
}

bool Coq_Pos::testbit(const Positive &p, const N &n) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<N::N0>(n.v())) {
      return true;
    } else {
      const auto &[n0] = std::get<N::Npos>(n.v());
      return testbit(*p0, pred_N(n0));
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<N::N0>(n.v())) {
      return false;
    } else {
      const auto &[n0] = std::get<N::Npos>(n.v());
      return testbit(*p0, pred_N(n0));
    }
  } else {
    if (std::holds_alternative<N::N0>(n.v())) {
      return true;
    } else {
      return false;
    }
  }
}

Positive Coq_Pos::of_nat(uint64_t n) {
  if (n == 0) {
    return Positive::xh();
  }
  uint64_t x = n - 1;
  return x == 0 ? Positive::xh() : succ(of_nat(x));
}

Positive Coq_Pos::of_uint_acc(const Uint &d, Positive acc) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return acc;
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[l] = std::get<Uint::D0>(d.v());
    return of_uint_acc(
        *l, mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                std::move(acc)));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[l] = std::get<Uint::D1>(d.v());
    return of_uint_acc(
        *l, add(Positive::xh(),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[l] = std::get<Uint::D2>(d.v());
    return of_uint_acc(
        *l, add(Positive::xo(Positive::xh()),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[l] = std::get<Uint::D3>(d.v());
    return of_uint_acc(
        *l, add(Positive::xi(Positive::xh()),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[l] = std::get<Uint::D4>(d.v());
    return of_uint_acc(
        *l, add(Positive::xo(Positive::xo(Positive::xh())),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[l] = std::get<Uint::D5>(d.v());
    return of_uint_acc(
        *l, add(Positive::xi(Positive::xo(Positive::xh())),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[l] = std::get<Uint::D6>(d.v());
    return of_uint_acc(
        *l, add(Positive::xo(Positive::xi(Positive::xh())),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[l] = std::get<Uint::D7>(d.v());
    return of_uint_acc(
        *l, add(Positive::xi(Positive::xi(Positive::xh())),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[l] = std::get<Uint::D8>(d.v());
    return of_uint_acc(
        *l, add(Positive::xo(Positive::xo(Positive::xo(Positive::xh()))),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  } else {
    const auto &[l] = std::get<Uint::D9>(d.v());
    return of_uint_acc(
        *l, add(Positive::xi(Positive::xo(Positive::xo(Positive::xh()))),
                mul(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))),
                    std::move(acc))));
  }
}

N Coq_Pos::of_uint(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return N::n0();
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[l] = std::get<Uint::D0>(d.v());
    return of_uint(*l);
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[l] = std::get<Uint::D1>(d.v());
    return N::npos(of_uint_acc(*l, Positive::xh()));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[l] = std::get<Uint::D2>(d.v());
    return N::npos(of_uint_acc(*l, Positive::xo(Positive::xh())));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[l] = std::get<Uint::D3>(d.v());
    return N::npos(of_uint_acc(*l, Positive::xi(Positive::xh())));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[l] = std::get<Uint::D4>(d.v());
    return N::npos(of_uint_acc(*l, Positive::xo(Positive::xo(Positive::xh()))));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[l] = std::get<Uint::D5>(d.v());
    return N::npos(of_uint_acc(*l, Positive::xi(Positive::xo(Positive::xh()))));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[l] = std::get<Uint::D6>(d.v());
    return N::npos(of_uint_acc(*l, Positive::xo(Positive::xi(Positive::xh()))));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[l] = std::get<Uint::D7>(d.v());
    return N::npos(of_uint_acc(*l, Positive::xi(Positive::xi(Positive::xh()))));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[l] = std::get<Uint::D8>(d.v());
    return N::npos(of_uint_acc(
        *l, Positive::xo(Positive::xo(Positive::xo(Positive::xh())))));
  } else {
    const auto &[l] = std::get<Uint::D9>(d.v());
    return N::npos(of_uint_acc(
        *l, Positive::xi(Positive::xo(Positive::xo(Positive::xh())))));
  }
}

Positive Coq_Pos::of_hex_uint_acc(const Uint0 &d, Positive acc) {
  if (std::holds_alternative<Uint0::Nil0>(d.v())) {
    return acc;
  } else if (std::holds_alternative<Uint0::D10>(d.v())) {
    const auto &[l] = std::get<Uint0::D10>(d.v());
    return of_hex_uint_acc(*l, mul(Positive::xo(Positive::xo(
                                   Positive::xo(Positive::xo(Positive::xh())))),
                                   std::move(acc)));
  } else if (std::holds_alternative<Uint0::D11>(d.v())) {
    const auto &[l] = std::get<Uint0::D11>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xh(),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D12>(d.v())) {
    const auto &[l] = std::get<Uint0::D12>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xo(Positive::xh()),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D13>(d.v())) {
    const auto &[l] = std::get<Uint0::D13>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xi(Positive::xh()),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D14>(d.v())) {
    const auto &[l] = std::get<Uint0::D14>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xo(Positive::xo(Positive::xh())),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D15>(d.v())) {
    const auto &[l] = std::get<Uint0::D15>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xi(Positive::xo(Positive::xh())),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D16>(d.v())) {
    const auto &[l] = std::get<Uint0::D16>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xo(Positive::xi(Positive::xh())),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D17>(d.v())) {
    const auto &[l] = std::get<Uint0::D17>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xi(Positive::xi(Positive::xh())),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D18>(d.v())) {
    const auto &[l] = std::get<Uint0::D18>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xo(
                                   Positive::xo(Positive::xo(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::D19>(d.v())) {
    const auto &[l] = std::get<Uint0::D19>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xi(
                                   Positive::xo(Positive::xo(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::Da>(d.v())) {
    const auto &[l] = std::get<Uint0::Da>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xo(
                                   Positive::xi(Positive::xo(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::Db>(d.v())) {
    const auto &[l] = std::get<Uint0::Db>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xi(
                                   Positive::xi(Positive::xo(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::Dc>(d.v())) {
    const auto &[l] = std::get<Uint0::Dc>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xo(
                                   Positive::xo(Positive::xi(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::Dd>(d.v())) {
    const auto &[l] = std::get<Uint0::Dd>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xi(
                                   Positive::xo(Positive::xi(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else if (std::holds_alternative<Uint0::De>(d.v())) {
    const auto &[l] = std::get<Uint0::De>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xo(
                                   Positive::xi(Positive::xi(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  } else {
    const auto &[l] = std::get<Uint0::Df>(d.v());
    return of_hex_uint_acc(*l, add(Positive::xi(
                                   Positive::xi(Positive::xi(Positive::xh()))),
                                   mul(Positive::xo(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))),
                                       std::move(acc))));
  }
}

N Coq_Pos::of_hex_uint(const Uint0 &d) {
  if (std::holds_alternative<Uint0::Nil0>(d.v())) {
    return N::n0();
  } else if (std::holds_alternative<Uint0::D10>(d.v())) {
    const auto &[l] = std::get<Uint0::D10>(d.v());
    return of_hex_uint(*l);
  } else if (std::holds_alternative<Uint0::D11>(d.v())) {
    const auto &[l] = std::get<Uint0::D11>(d.v());
    return N::npos(of_hex_uint_acc(*l, Positive::xh()));
  } else if (std::holds_alternative<Uint0::D12>(d.v())) {
    const auto &[l] = std::get<Uint0::D12>(d.v());
    return N::npos(of_hex_uint_acc(*l, Positive::xo(Positive::xh())));
  } else if (std::holds_alternative<Uint0::D13>(d.v())) {
    const auto &[l] = std::get<Uint0::D13>(d.v());
    return N::npos(of_hex_uint_acc(*l, Positive::xi(Positive::xh())));
  } else if (std::holds_alternative<Uint0::D14>(d.v())) {
    const auto &[l] = std::get<Uint0::D14>(d.v());
    return N::npos(
        of_hex_uint_acc(*l, Positive::xo(Positive::xo(Positive::xh()))));
  } else if (std::holds_alternative<Uint0::D15>(d.v())) {
    const auto &[l] = std::get<Uint0::D15>(d.v());
    return N::npos(
        of_hex_uint_acc(*l, Positive::xi(Positive::xo(Positive::xh()))));
  } else if (std::holds_alternative<Uint0::D16>(d.v())) {
    const auto &[l] = std::get<Uint0::D16>(d.v());
    return N::npos(
        of_hex_uint_acc(*l, Positive::xo(Positive::xi(Positive::xh()))));
  } else if (std::holds_alternative<Uint0::D17>(d.v())) {
    const auto &[l] = std::get<Uint0::D17>(d.v());
    return N::npos(
        of_hex_uint_acc(*l, Positive::xi(Positive::xi(Positive::xh()))));
  } else if (std::holds_alternative<Uint0::D18>(d.v())) {
    const auto &[l] = std::get<Uint0::D18>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xo(Positive::xo(Positive::xo(Positive::xh())))));
  } else if (std::holds_alternative<Uint0::D19>(d.v())) {
    const auto &[l] = std::get<Uint0::D19>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xi(Positive::xo(Positive::xo(Positive::xh())))));
  } else if (std::holds_alternative<Uint0::Da>(d.v())) {
    const auto &[l] = std::get<Uint0::Da>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xo(Positive::xi(Positive::xo(Positive::xh())))));
  } else if (std::holds_alternative<Uint0::Db>(d.v())) {
    const auto &[l] = std::get<Uint0::Db>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xi(Positive::xi(Positive::xo(Positive::xh())))));
  } else if (std::holds_alternative<Uint0::Dc>(d.v())) {
    const auto &[l] = std::get<Uint0::Dc>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xo(Positive::xo(Positive::xi(Positive::xh())))));
  } else if (std::holds_alternative<Uint0::Dd>(d.v())) {
    const auto &[l] = std::get<Uint0::Dd>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xi(Positive::xo(Positive::xi(Positive::xh())))));
  } else if (std::holds_alternative<Uint0::De>(d.v())) {
    const auto &[l] = std::get<Uint0::De>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xo(Positive::xi(Positive::xi(Positive::xh())))));
  } else {
    const auto &[l] = std::get<Uint0::Df>(d.v());
    return N::npos(of_hex_uint_acc(
        *l, Positive::xi(Positive::xi(Positive::xi(Positive::xh())))));
  }
}

N Coq_Pos::of_num_uint(const Uint1 &d) {
  if (std::holds_alternative<Uint1::UIntDecimal>(d.v())) {
    const auto &[d0] = std::get<Uint1::UIntDecimal>(d.v());
    return of_uint(d0);
  } else {
    const auto &[d0] = std::get<Uint1::UIntHexadecimal>(d.v());
    return of_hex_uint(d0);
  }
}

std::optional<Positive> Coq_Pos::of_int(const Signed_int &d) {
  if (std::holds_alternative<Signed_int::Pos>(d.v())) {
    const auto &[d0] = std::get<Signed_int::Pos>(d.v());
    auto &&_sv0 = of_uint(d0);
    if (std::holds_alternative<N::N0>(_sv0.v())) {
      return std::optional<Positive>();
    } else {
      const auto &[p] = std::get<N::Npos>(_sv0.v());
      return std::make_optional<Positive>(p);
    }
  } else {
    return std::optional<Positive>();
  }
}

std::optional<Positive> Coq_Pos::of_hex_int(const Signed_int0 &d) {
  if (std::holds_alternative<Signed_int0::Pos0>(d.v())) {
    const auto &[d0] = std::get<Signed_int0::Pos0>(d.v());
    auto &&_sv0 = of_hex_uint(d0);
    if (std::holds_alternative<N::N0>(_sv0.v())) {
      return std::optional<Positive>();
    } else {
      const auto &[p] = std::get<N::Npos>(_sv0.v());
      return std::make_optional<Positive>(p);
    }
  } else {
    return std::optional<Positive>();
  }
}

std::optional<Positive> Coq_Pos::of_num_int(const Signed_int1 &d) {
  if (std::holds_alternative<Signed_int1::IntDecimal>(d.v())) {
    const auto &[d0] = std::get<Signed_int1::IntDecimal>(d.v());
    return of_int(d0);
  } else {
    const auto &[d0] = std::get<Signed_int1::IntHexadecimal>(d.v());
    return of_hex_int(d0);
  }
}

Uint Coq_Pos::to_little_uint(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return Little::succ_double(to_little_uint(*p0));
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return Little::double_(to_little_uint(*p0));
  } else {
    return Uint::d1(Uint::nil());
  }
}

Uint Coq_Pos::to_uint(const Positive &p) { return to_little_uint(p).rev(); }

Uint0 Coq_Pos::to_little_hex_uint(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return Coq_Little::succ_double(to_little_hex_uint(*p0));
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return Coq_Little::double_(to_little_hex_uint(*p0));
  } else {
    return Uint0::d11(Uint0::nil0());
  }
}

Uint0 Coq_Pos::to_hex_uint(const Positive &p) {
  return to_little_hex_uint(p).rev0();
}

Uint1 Coq_Pos::to_num_uint(const Positive &p) {
  return Uint1::uintdecimal(to_uint(p));
}

Uint1 Coq_Pos::to_num_hex_uint(const Positive &n) {
  return Uint1::uinthexadecimal(to_hex_uint(n));
}

Signed_int Coq_Pos::to_int(const Positive &n) {
  return Signed_int::pos(to_uint(n));
}

Signed_int0 Coq_Pos::to_hex_int(const Positive &p) {
  return Signed_int0::pos0(to_hex_uint(p));
}

Signed_int1 Coq_Pos::to_num_int(const Positive &n) {
  return Signed_int1::intdecimal(to_int(n));
}

Signed_int1 Coq_Pos::to_num_hex_int(const Positive &n) {
  return Signed_int1::inthexadecimal(to_hex_int(n));
}

bool Coq_Pos::eq_dec(const Positive &p, const Positive &x0) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<Positive::XI>(x0.v())) {
      const auto &[p1] = std::get<Positive::XI>(x0.v());
      if (eq_dec(*p0, *p1)) {
        return true;
      }
      return false;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<Positive::XO>(x0.v())) {
      const auto &[p1] = std::get<Positive::XO>(x0.v());
      if (eq_dec(*p0, *p1)) {
        return true;
      }
      return false;
    } else {
      return false;
    }
  } else {
    if (std::holds_alternative<Positive::XH>(x0.v())) {
      return true;
    } else {
      return false;
    }
  }
}

Coq_Pos::PeanoView Coq_Pos::peanoView(const Positive &p) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return peanoView(*p0).peanoView_xI(*p0);
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return peanoView(*p0).peanoView_xO(*p0);
  } else {
    return PeanoView::peanoone();
  }
}

Reflect Coq_Pos::eqb_spec(const Positive &x, const Positive &y) {
  return Bool::iff_reflect(eqb(x, y));
}

Comparison Coq_Pos::switch_Eq(Comparison c, Comparison c_) {
  switch (c_) {
  case Comparison::EQ: {
    return c;
  }
  case Comparison::LT: {
    return Comparison::LT;
  }
  case Comparison::GT: {
    return Comparison::GT;
  }
  default:
    std::unreachable();
  }
}

Reflect Coq_Pos::leb_spec0(const Positive &x, const Positive &y) {
  return Bool::iff_reflect(leb(x, y));
}

Reflect Coq_Pos::ltb_spec0(const Positive &x, const Positive &y) {
  return Bool::iff_reflect(ltb(x, y));
}

bool Coq_Pos::Private_Dec::max_dec(Positive n, Positive m0) {
  return max_case<bool>(
      std::move(n),
      std::move(m0),
      [](Positive, Positive, bool h0) -> bool {
        if (h0) {
          return true;
        }
        return false;
      },
      true,
      false);
}

bool Coq_Pos::Private_Dec::min_dec(Positive n, Positive m0) {
  return min_case<bool>(
      std::move(n),
      std::move(m0),
      [](Positive, Positive, bool h0) -> bool {
        if (h0) {
          return true;
        }
        return false;
      },
      true,
      false);
}

bool Coq_Pos::max_dec(Positive n, Positive m0) {
  return Private_Dec::max_dec(std::move(n), std::move(m0));
}

bool Coq_Pos::min_dec(Positive n, Positive m0) {
  return Private_Dec::min_dec(std::move(n), std::move(m0));
}

Compare<Positive> Positive_as_OT::compare(const Positive &x,
                                          const Positive &y) {
  switch (Coq_Pos::compare(x, y)) {
  case Comparison::EQ: {
    return Compare<Positive>::eq();
  }
  case Comparison::LT: {
    return Compare<Positive>::lt();
  }
  case Comparison::GT: {
    return Compare<Positive>::gt();
  }
  default:
    std::unreachable();
  }
}

bool Positive_as_OT::eq_dec(const Positive &x, const Positive &y) {
  return Coq_Pos::eq_dec(x, y);
}

CompareSpecT Datatypes::CompareSpec2Type(Comparison c) {
  switch (c) {
  case Comparison::EQ: {
    return CompareSpecT::COMPEQT;
  }
  case Comparison::LT: {
    return CompareSpecT::COMPLTT;
  }
  case Comparison::GT: {
    return CompareSpecT::COMPGTT;
  }
  default:
    std::unreachable();
  }
}

Reflect Bool::iff_reflect(bool b) {
  if (b) {
    return Reflect::REFLECTT;
  }
  return Reflect::REFLECTF;
}
