#include "self_comparison_werror.h"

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

bool BinNat::eqb(const N &n, const N &m) {
  if (std::holds_alternative<N::N0>(n.v())) {
    if (std::holds_alternative<N::N0>(m.v())) {
      return true;
    } else {
      return false;
    }
  } else {
    const auto &[p] = std::get<N::Npos>(n.v());
    if (std::holds_alternative<N::N0>(m.v())) {
      return false;
    } else {
      const auto &[q] = std::get<N::Npos>(m.v());
      return Pos::eqb(p, q);
    }
  }
}

bool BinNat::ltb(const N &x, const N &y) {
  switch (compare(x, y)) {
  case Comparison::LT: {
    return true;
  }
  default: {
    return false;
  }
  }
}

Comparison BinInt::compare(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return Comparison::EQ;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      return Comparison::LT;
    } else {
      return Comparison::GT;
    }
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x_] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Pos::compare(x_, y_);
    } else {
      return Comparison::GT;
    }
  } else {
    const auto &[x_] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Zneg>(y.v())) {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Datatypes::CompOpp(Pos::compare(x_, y_));
    } else {
      return Comparison::LT;
    }
  }
}

bool BinInt::leb(const Z &x, const Z &y) {
  switch (compare(x, y)) {
  case Comparison::GT: {
    return false;
  }
  default: {
    return true;
  }
  }
}

bool BinInt::ltb(const Z &x, const Z &y) {
  switch (compare(x, y)) {
  case Comparison::LT: {
    return true;
  }
  default: {
    return false;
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

bool SelfComparisonWerror::le_self(uint64_t) { return true; }

bool SelfComparisonWerror::eq_self(uint64_t _x) { return le_self(_x); }

bool SelfComparisonWerror::lt_self(uint64_t) { return false; }

bool SelfComparisonWerror::bool_eq_self(bool) { return true; }

bool SelfComparisonWerror::z_le_self(const Z &) { return true; }

bool SelfComparisonWerror::z_eq_self(const Z &_x) { return z_le_self(_x); }

bool SelfComparisonWerror::z_lt_self(const Z &) { return false; }

bool SelfComparisonWerror::n_le_self(const N &) { return true; }

bool SelfComparisonWerror::n_eq_self(const N &_x) { return n_le_self(_x); }

bool SelfComparisonWerror::n_lt_self(const N &) { return false; }

bool SelfComparisonWerror::pos_le_self(const Positive &) { return true; }

bool SelfComparisonWerror::pos_eq_self(const Positive &_x) {
  return pos_le_self(_x);
}

bool SelfComparisonWerror::pos_lt_self(const Positive &) { return false; }

bool SelfComparisonWerror::rec_arg(const List<uint64_t> &l, uint64_t, bool b) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return b;
  } else {
    const auto &[_, r] = std::get<List<uint64_t>::Cons>(l.v());
    return rec_arg(*r, 0, true);
  }
}

bool SelfComparisonWerror::proj_le_self(const SelfComparisonWerror::pt &) {
  return true;
}

Comparison Datatypes::CompOpp(Comparison r) {
  switch (r) {
  case Comparison::EQ: {
    return Comparison::EQ;
  }
  case Comparison::LT: {
    return Comparison::GT;
  }
  case Comparison::GT: {
    return Comparison::LT;
  }
  default:
    std::unreachable();
  }
}
