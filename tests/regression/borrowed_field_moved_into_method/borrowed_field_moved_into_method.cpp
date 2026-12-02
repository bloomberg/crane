#include "borrowed_field_moved_into_method.h"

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

Positive Pos::succ(const Positive &x) {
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

Positive Pos::add(const Positive &x, const Positive &y) {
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

Positive Pos::add_carry(const Positive &x, const Positive &y) {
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

Positive Pos::pred_double(const Positive &x) {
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

Pos::mask Pos::succ_double_mask(const Pos::mask &x) {
  if (std::holds_alternative<Pos::mask::IsNul>(x.v())) {
    return mask::ispos(Positive::xh());
  } else if (std::holds_alternative<Pos::mask::IsPos>(x.v())) {
    const auto &[p] = std::get<Pos::mask::IsPos>(x.v());
    return mask::ispos(Positive::xi(p));
  } else {
    return mask::isneg();
  }
}

Pos::mask Pos::double_mask(const Pos::mask &x) {
  if (std::holds_alternative<Pos::mask::IsNul>(x.v())) {
    return mask::isnul();
  } else if (std::holds_alternative<Pos::mask::IsPos>(x.v())) {
    const auto &[p] = std::get<Pos::mask::IsPos>(x.v());
    return mask::ispos(Positive::xo(p));
  } else {
    return mask::isneg();
  }
}

Pos::mask Pos::double_pred_mask(const Positive &x) {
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

Pos::mask Pos::sub_mask(const Positive &x, const Positive &y) {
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

Pos::mask Pos::sub_mask_carry(const Positive &x, const Positive &y) {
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

Positive Pos::mul(const Positive &x, Positive y) {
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

Comparison Pos::compare_cont(Comparison r, const Positive &x,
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

Comparison Pos::compare(const Positive &x, const Positive &y) {
  return compare_cont(Comparison::EQ, x, y);
}

bool Pos::eqb(const Positive &p, const Positive &q) {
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

Positive Pos::of_succ_nat(const Nat &n) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return Positive::xh();
  } else {
    const auto &[x] = std::get<Nat::S>(n.v());
    return succ(of_succ_nat(*x));
  }
}

N BinNat::succ_double(const N &x) {
  if (std::holds_alternative<N::N0>(x.v())) {
    return N::npos(Positive::xh());
  } else {
    const auto &[p] = std::get<N::Npos>(x.v());
    return N::npos(Positive::xi(p));
  }
}

N BinNat::double_(const N &n) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return N::n0();
  } else {
    const auto &[p] = std::get<N::Npos>(n.v());
    return N::npos(Positive::xo(p));
  }
}

N BinNat::sub(const N &n, const N &m) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return N::n0();
  } else {
    const auto &[n_] = std::get<N::Npos>(n.v());
    if (std::holds_alternative<N::N0>(m.v())) {
      return n;
    } else {
      const auto &[m_] = std::get<N::Npos>(m.v());
      auto &&_sv1 = Pos::sub_mask(n_, m_);
      if (std::holds_alternative<Pos::mask::IsPos>(_sv1.v())) {
        const auto &[p] = std::get<Pos::mask::IsPos>(_sv1.v());
        return N::npos(p);
      } else {
        return N::n0();
      }
    }
  }
}

Comparison BinNat::compare(const N &n, const N &m) {
  if (std::holds_alternative<N::N0>(n.v())) {
    if (std::holds_alternative<N::N0>(m.v())) {
      return Comparison::EQ;
    } else {
      return Comparison::LT;
    }
  } else {
    const auto &[n_] = std::get<N::Npos>(n.v());
    if (std::holds_alternative<N::N0>(m.v())) {
      return Comparison::GT;
    } else {
      const auto &[m_] = std::get<N::Npos>(m.v());
      return Pos::compare(n_, m_);
    }
  }
}

bool BinNat::leb(const N &x, const N &y) {
  switch (compare(x, y)) {
  case Comparison::GT: {
    return false;
  }
  default: {
    return true;
  }
  }
}

std::pair<N, N> BinNat::pos_div_eucl(const Positive &a, const N &b) {
  if (std::holds_alternative<Positive::XI>(a.v())) {
    const auto &[a_] = std::get<Positive::XI>(a.v());
    auto [q, r] = pos_div_eucl(*a_, b);
    N r_ = succ_double(r);
    return leb(b, r_) ? std::make_pair(succ_double(q), sub(r_, b))
                      : std::make_pair(double_(q), std::move(r_));
  } else if (std::holds_alternative<Positive::XO>(a.v())) {
    const auto &[a_] = std::get<Positive::XO>(a.v());
    auto [q, r] = pos_div_eucl(*a_, b);
    N r_ = double_(r);
    return leb(b, r_) ? std::make_pair(succ_double(q), sub(r_, b))
                      : std::make_pair(double_(q), std::move(r_));
  } else {
    if (std::holds_alternative<N::N0>(b.v())) {
      return std::make_pair(N::n0(), N::npos(Positive::xh()));
    } else {
      const auto &[p] = std::get<N::Npos>(b.v());
      if (std::holds_alternative<Positive::XH>(p.v())) {
        return std::make_pair(N::npos(Positive::xh()), N::n0());
      } else {
        return std::make_pair(N::n0(), N::npos(Positive::xh()));
      }
    }
  }
}

N BinNat::mul(const N &n, const N &m) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return N::n0();
  } else {
    const auto &[p] = std::get<N::Npos>(n.v());
    if (std::holds_alternative<N::N0>(m.v())) {
      return N::n0();
    } else {
      const auto &[q] = std::get<N::Npos>(m.v());
      return N::npos(Coq_Pos::mul(p, q));
    }
  }
}

std::pair<N, N> BinNat::div_eucl(const N &a, const N &b) {
  if (std::holds_alternative<N::N0>(a.v())) {
    return std::make_pair(N::n0(), N::n0());
  } else {
    const auto &[na] = std::get<N::Npos>(a.v());
    if (std::holds_alternative<N::N0>(b.v())) {
      return std::make_pair(N::n0(), a);
    } else {
      return pos_div_eucl(na, b);
    }
  }
}

N BinNat::div(const N &a, const N &b) { return div_eucl(a, b).first; }

Z BinInt::double_(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Positive::xo(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Positive::xo(p));
  }
}

Z BinInt::succ_double(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::zpos(Positive::xh());
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Positive::xi(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Pos::pred_double(p));
  }
}

Z BinInt::pred_double(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::zneg(Positive::xh());
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Pos::pred_double(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Positive::xi(p));
  }
}

Z BinInt::pos_sub(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return double_(pos_sub(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return succ_double(pos_sub(*p, *q));
    } else {
      return Z::zpos(Positive::xo(crane::shared_child(p)));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return pred_double(pos_sub(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return double_(pos_sub(*p, *q));
    } else {
      return Z::zpos(Pos::pred_double(*p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Z::zneg(Positive::xo(crane::shared_child(q)));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Z::zneg(Pos::pred_double(*q));
    } else {
      return Z::z0();
    }
  }
}

Z BinInt::add(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return y;
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x_] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return x;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Z::zpos(Pos::add(x_, y_));
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return pos_sub(x_, y_);
    }
  } else {
    const auto &[x_] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return x;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return pos_sub(y_, x_);
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Z::zneg(Pos::add(x_, y_));
    }
  }
}

Z BinInt::mul(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x_] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return Z::z0();
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Z::zpos(Pos::mul(x_, y_));
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Z::zneg(Pos::mul(x_, y_));
    }
  } else {
    const auto &[x_] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return Z::z0();
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Z::zneg(Pos::mul(x_, y_));
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Z::zpos(Pos::mul(x_, y_));
    }
  }
}

bool BinInt::eqb(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return true;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[q] = std::get<Z::Zpos>(y.v());
      return Pos::eqb(p, q);
    } else {
      return false;
    }
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Zneg>(y.v())) {
      const auto &[q] = std::get<Z::Zneg>(y.v());
      return Pos::eqb(p, q);
    } else {
      return false;
    }
  }
}

Z BinInt::of_nat(const Nat &n) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return Z::z0();
  } else {
    const auto &[n0] = std::get<Nat::S>(n.v());
    return Z::zpos(Pos::of_succ_nat(*n0));
  }
}

Z BinInt::of_N(const N &n) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return Z::z0();
  } else {
    const auto &[p] = std::get<N::Npos>(n.v());
    return Z::zpos(p);
  }
}

N BorrowedFieldMovedIntoMethod::sz(const BfmTypes::ty &t) {
  if (std::holds_alternative<BfmTypes::ty::TB>(t.v())) {
    const auto &[n] = std::get<BfmTypes::ty::TB>(t.v());
    return BinNat::div(N::npos(n), N::npos(Positive::xo(Positive::xo(
                                       Positive::xo(Positive::xh())))));
  } else if (std::holds_alternative<BfmTypes::ty::TS>(t.v())) {
    return N::n0();
  } else {
    const auto &[_, n, t0] = std::get<BfmTypes::ty::TA>(t.v());
    return BinNat::mul(n, sz(*t0));
  }
}

Z BorrowedFieldMovedIntoMethod::get(const std::optional<Z> &o) {
  if (o.has_value()) {
    const Z &z = *o;
    return z;
  }
  return Z::z0();
}

bool BorrowedFieldMovedIntoMethod::check() {
  return BinInt::eqb(
      BinInt::add(
          get(walk<BorrowedFieldMovedIntoMethod::SizeI>(
              arr, Z::z0(), List<Nat>::cons(Nat::s(Nat::s(Nat::s(Nat::o()))),
                                            List<Nat>::nil()))),
          get(walk<BorrowedFieldMovedIntoMethod::SizeI>(
              arr, Z::z0(), List<Nat>::cons(Nat::s(Nat::s(Nat::s(Nat::o()))),
                                            List<Nat>::nil())))),
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))));
}
