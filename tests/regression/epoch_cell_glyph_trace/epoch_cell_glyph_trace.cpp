#include "epoch_cell_glyph_trace.h"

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

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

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

Z BinInt::opp(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x0] = std::get<Z::Zpos>(x.v());
    return Z::zneg(x0);
  } else {
    const auto &[x0] = std::get<Z::Zneg>(x.v());
    return Z::zpos(x0);
  }
}

Z BinInt::sub(const Z &m, const Z &n) { return add(m, opp(n)); }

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

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Pos::to_nat(p);
  } else {
    return 0;
  }
}

std::pair<Z, Z> BinInt::pos_div_eucl(const Positive &a, const Z &b) {
  if (std::holds_alternative<Positive::XI>(a.v())) {
    const auto &[a_] = std::get<Positive::XI>(a.v());
    auto [q, r] = pos_div_eucl(*a_, b);
    Z r_ = add(mul(Z::zpos(Positive::xo(Positive::xh())), r),
               Z::zpos(Positive::xh()));
    if (ltb(r_, b)) {
      return std::make_pair(mul(Z::zpos(Positive::xo(Positive::xh())), q),
                            std::move(r_));
    }
    return std::make_pair(add(mul(Z::zpos(Positive::xo(Positive::xh())), q),
                              Z::zpos(Positive::xh())),
                          sub(r_, b));
  } else if (std::holds_alternative<Positive::XO>(a.v())) {
    const auto &[a_] = std::get<Positive::XO>(a.v());
    auto [q, r] = pos_div_eucl(*a_, b);
    Z r_ = mul(Z::zpos(Positive::xo(Positive::xh())), r);
    if (ltb(r_, b)) {
      return std::make_pair(mul(Z::zpos(Positive::xo(Positive::xh())), q),
                            std::move(r_));
    }
    return std::make_pair(add(mul(Z::zpos(Positive::xo(Positive::xh())), q),
                              Z::zpos(Positive::xh())),
                          sub(r_, b));
  } else {
    return leb(Z::zpos(Positive::xo(Positive::xh())), b)
        ? std::make_pair(Z::z0(), Z::zpos(Positive::xh()))
        : std::make_pair(Z::zpos(Positive::xh()), Z::z0());
  }
}

std::pair<Z, Z> BinInt::div_eucl(const Z &a, const Z &b) {
  if (std::holds_alternative<Z::Z0>(a.v())) {
    return std::make_pair(Z::z0(), Z::z0());
  } else if (std::holds_alternative<Z::Zpos>(a.v())) {
    const auto &[a_] = std::get<Z::Zpos>(a.v());
    if (std::holds_alternative<Z::Z0>(b.v())) {
      return std::make_pair(Z::z0(), a);
    } else if (std::holds_alternative<Z::Zpos>(b.v())) {
      return pos_div_eucl(a_, b);
    } else {
      const auto &[b_] = std::get<Z::Zneg>(b.v());
      auto [q, r] = pos_div_eucl(a_, Z::zpos(b_));
      if (std::holds_alternative<Z::Z0>(r.v())) {
        return std::make_pair(opp(q), Z::z0());
      } else {
        return std::make_pair(opp(add(q, Z::zpos(Positive::xh()))), add(b, r));
      }
    }
  } else {
    const auto &[a_] = std::get<Z::Zneg>(a.v());
    if (std::holds_alternative<Z::Z0>(b.v())) {
      return std::make_pair(Z::z0(), a);
    } else if (std::holds_alternative<Z::Zpos>(b.v())) {
      auto [q, r] = pos_div_eucl(a_, b);
      if (std::holds_alternative<Z::Z0>(r.v())) {
        return std::make_pair(opp(q), Z::z0());
      } else {
        return std::make_pair(opp(add(q, Z::zpos(Positive::xh()))), sub(b, r));
      }
    } else {
      const auto &[b_] = std::get<Z::Zneg>(b.v());
      auto [q, r] = pos_div_eucl(a_, Z::zpos(b_));
      return std::make_pair(std::move(q), opp(r));
    }
  }
}

Z BinInt::div(const Z &a, const Z &b) {
  auto [q, _] = div_eucl(a, b);
  return std::move(q);
}

Z BinInt::modulo(const Z &a, const Z &b) {
  auto [_, r] = div_eucl(a, b);
  return std::move(r);
}

Z BinInt::abs(const Z &z) {
  if (std::holds_alternative<Z::Z0>(z.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Z::zpos(p);
  } else {
    const auto &[p] = std::get<Z::Zneg>(z.v());
    return Z::zpos(p);
  }
}

uint64_t
EpochCellGlyphTraceCase::phase_code(EpochCellGlyphTraceCase::LunarPhase p) {
  switch (p) {
  case LunarPhase::NEWMOON: {
    return 0;
  }
  case LunarPhase::FIRSTQUARTER: {
    return 1;
  }
  case LunarPhase::FULLMOON: {
    return 2;
  }
  case LunarPhase::LASTQUARTER: {
    return 3;
  }
  default:
    std::unreachable();
  }
}

EpochCellGlyphTraceCase::LunarPhase
EpochCellGlyphTraceCase::phase_from_angle(const Z &angle_deg) {
  Z wrapped = BinInt::modulo(
      angle_deg,
      Z::zpos(Positive::xo(Positive::xo(Positive::xo(Positive::xi(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh()))))))))));
  if (BinInt::ltb(wrapped, Z::zpos(Positive::xi(Positive::xo(Positive::xi(
                               Positive::xi(Positive::xo(Positive::xh())))))))) {
    return LunarPhase::NEWMOON;
  }
  if (BinInt::ltb(
          wrapped,
          Z::zpos(Positive::xi(Positive::xi(Positive::xi(Positive::xo(
              Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))))))) {
    return LunarPhase::FIRSTQUARTER;
  }
  if (BinInt::ltb(
          wrapped,
          Z::zpos(Positive::xi(Positive::xo(Positive::xo(Positive::xo(
              Positive::xo(Positive::xi(Positive::xi(Positive::xh())))))))))) {
    return LunarPhase::FULLMOON;
  }
  if (BinInt::ltb(wrapped,
                  Z::zpos(Positive::xi(Positive::xi(
                      Positive::xo(Positive::xi(Positive::xi(Positive::xi(
                          Positive::xo(Positive::xo(Positive::xh()))))))))))) {
    return LunarPhase::LASTQUARTER;
  }
  return LunarPhase::NEWMOON;
}

uint64_t
EpochCellGlyphTraceCase::zodiac_code(EpochCellGlyphTraceCase::ZodiacSign z) {
  switch (z) {
  case ZodiacSign::ARIES: {
    return 0;
  }
  case ZodiacSign::TAURUS: {
    return 1;
  }
  case ZodiacSign::GEMINI: {
    return 2;
  }
  case ZodiacSign::CANCER: {
    return 3;
  }
  case ZodiacSign::LEO: {
    return 4;
  }
  case ZodiacSign::VIRGO: {
    return 5;
  }
  case ZodiacSign::LIBRA: {
    return 6;
  }
  case ZodiacSign::SCORPIO: {
    return 7;
  }
  case ZodiacSign::SAGITTARIUS: {
    return 8;
  }
  case ZodiacSign::CAPRICORN: {
    return 9;
  }
  case ZodiacSign::AQUARIUS: {
    return 10;
  }
  case ZodiacSign::PISCES: {
    return 11;
  }
  default:
    std::unreachable();
  }
}

bool EpochCellGlyphTraceCase::eclipse_possible_at_dial(const Z &dial_pos) {
  if (BinInt::eqb(dial_pos, Z::zpos(Positive::xh()))) {
    return true;
  }
  if (BinInt::eqb(dial_pos,
                  Z::zpos(Positive::xo(Positive::xi(Positive::xh()))))) {
    return true;
  }
  if (BinInt::eqb(dial_pos, Z::zpos(Positive::xo(
                                Positive::xo(Positive::xi(Positive::xh())))))) {
    return true;
  }
  if (BinInt::eqb(dial_pos, Z::zpos(Positive::xi(Positive::xo(
                                Positive::xo(Positive::xo(Positive::xh()))))))) {
    return true;
  }
  return false;
}

EpochCellGlyphTraceCase::MechanismState EpochCellGlyphTraceCase::step(
    const EpochCellGlyphTraceCase::MechanismState &s) {
  return MechanismState{BinInt::add(s.crank_position, Z::zpos(Positive::xh())),
                        BinInt::modulo(BinInt::add(s.metonic_dial,
                                                   Z::zpos(Positive::xh())),
                                       metonic_modulus),
                        BinInt::modulo(
                            BinInt::add(s.saros_dial, Z::zpos(Positive::xh())),
                            saros_modulus),
                        BinInt::modulo(BinInt::add(s.callippic_dial,
                                                   Z::zpos(Positive::xh())),
                                       callippic_modulus),
                        BinInt::modulo(BinInt::add(s.exeligmos_dial,
                                                   Z::zpos(Positive::xh())),
                                       exeligmos_modulus),
                        BinInt::modulo(
                            BinInt::add(s.games_dial, Z::zpos(Positive::xh())),
                            games_modulus),
                        BinInt::modulo(BinInt::add(s.zodiac_position,
                                                   Z::zpos(Positive::xh())),
                                       zodiac_modulus)};
}

EpochCellGlyphTraceCase::MechanismState EpochCellGlyphTraceCase::step_reverse(
    const EpochCellGlyphTraceCase::MechanismState &s) {
  return MechanismState{BinInt::sub(s.crank_position, Z::zpos(Positive::xh())),
                        BinInt::modulo(
                            BinInt::add(BinInt::sub(s.metonic_dial,
                                                    Z::zpos(Positive::xh())),
                                        metonic_modulus),
                            metonic_modulus),
                        BinInt::modulo(
                            BinInt::add(BinInt::sub(s.saros_dial,
                                                    Z::zpos(Positive::xh())),
                                        saros_modulus),
                            saros_modulus),
                        BinInt::modulo(
                            BinInt::add(BinInt::sub(s.callippic_dial,
                                                    Z::zpos(Positive::xh())),
                                        callippic_modulus),
                            callippic_modulus),
                        BinInt::modulo(
                            BinInt::add(BinInt::sub(s.exeligmos_dial,
                                                    Z::zpos(Positive::xh())),
                                        exeligmos_modulus),
                            exeligmos_modulus),
                        BinInt::modulo(
                            BinInt::add(BinInt::sub(s.games_dial,
                                                    Z::zpos(Positive::xh())),
                                        games_modulus),
                            games_modulus),
                        BinInt::modulo(
                            BinInt::add(BinInt::sub(s.zodiac_position,
                                                    Z::zpos(Positive::xh())),
                                        zodiac_modulus),
                            zodiac_modulus)};
}

EpochCellGlyphTraceCase::MechanismState
EpochCellGlyphTraceCase::step_n(uint64_t n,
                                EpochCellGlyphTraceCase::MechanismState s) {
  if (n == 0) {
    return s;
  }
  uint64_t rest = n - 1;
  return step_n(rest, step(s));
}

EpochCellGlyphTraceCase::MechanismState
EpochCellGlyphTraceCase::state_at_cell(const Z &cell) {
  return MechanismState{cell, cell, cell, cell, cell, cell, cell};
}

EpochCellGlyphTraceCase::LunarPhase
EpochCellGlyphTraceCase::predict_moon_phase_from_state(
    const EpochCellGlyphTraceCase::MechanismState &s) {
  return phase_from_angle(
      BinInt::div(
          BinInt::mul(
              s.metonic_dial,
              Z::zpos(
                  Positive::xo(Positive::xo(
                      Positive::xo(Positive::xi(Positive::xo(Positive::xi(
                          Positive::xi(Positive::xo(Positive::xh())))))))))),
          Z::zpos(Positive::xi(Positive::xi(Positive::xo(Positive::xi(
              Positive::xo(Positive::xi(Positive::xi(Positive::xh()))))))))));
}

Z EpochCellGlyphTraceCase::predict_olympiad_year(
    const EpochCellGlyphTraceCase::MechanismState &s) {
  return BinInt::add(
      BinInt::modulo(s.games_dial,
                     Z::zpos(Positive::xo(Positive::xo(Positive::xh())))),
      Z::zpos(Positive::xh()));
}

EpochCellGlyphTraceCase::ZodiacSign
EpochCellGlyphTraceCase::predict_zodiac_sign(
    const EpochCellGlyphTraceCase::MechanismState &s) {
  Z deg = BinInt::modulo(
      s.zodiac_position,
      Z::zpos(Positive::xo(Positive::xo(Positive::xo(Positive::xi(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh()))))))))));
  if (BinInt::ltb(deg, Z::zpos(Positive::xo(Positive::xi(
                           Positive::xi(Positive::xi(Positive::xh()))))))) {
    return ZodiacSign::ARIES;
  }
  if (BinInt::ltb(deg, Z::zpos(Positive::xo(Positive::xo(Positive::xi(
                           Positive::xi(Positive::xi(Positive::xh())))))))) {
    return ZodiacSign::TAURUS;
  }
  if (BinInt::ltb(
          deg, Z::zpos(Positive::xo(Positive::xi(Positive::xo(
                   Positive::xi(Positive::xi(Positive::xo(Positive::xh()))))))))) {
    return ZodiacSign::GEMINI;
  }
  if (BinInt::ltb(
          deg, Z::zpos(Positive::xo(Positive::xo(Positive::xo(
                   Positive::xi(Positive::xi(Positive::xi(Positive::xh()))))))))) {
    return ZodiacSign::CANCER;
  }
  if (BinInt::ltb(
          deg,
          Z::zpos(Positive::xo(Positive::xi(Positive::xi(Positive::xo(
              Positive::xi(Positive::xo(Positive::xo(Positive::xh())))))))))) {
    return ZodiacSign::LEO;
  }
  if (BinInt::ltb(
          deg,
          Z::zpos(Positive::xo(Positive::xo(Positive::xi(Positive::xo(
              Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))))))) {
    return ZodiacSign::VIRGO;
  }
  if (BinInt::ltb(
          deg,
          Z::zpos(Positive::xo(Positive::xi(Positive::xo(Positive::xo(
              Positive::xi(Positive::xo(Positive::xi(Positive::xh())))))))))) {
    return ZodiacSign::LIBRA;
  }
  if (BinInt::ltb(
          deg,
          Z::zpos(Positive::xo(Positive::xo(Positive::xo(Positive::xo(
              Positive::xi(Positive::xi(Positive::xi(Positive::xh())))))))))) {
    return ZodiacSign::SCORPIO;
  }
  if (BinInt::ltb(deg,
                  Z::zpos(Positive::xo(Positive::xi(
                      Positive::xi(Positive::xi(Positive::xo(Positive::xo(
                          Positive::xo(Positive::xo(Positive::xh()))))))))))) {
    return ZodiacSign::SAGITTARIUS;
  }
  if (BinInt::ltb(deg,
                  Z::zpos(Positive::xo(Positive::xo(
                      Positive::xi(Positive::xi(Positive::xo(Positive::xi(
                          Positive::xo(Positive::xo(Positive::xh()))))))))))) {
    return ZodiacSign::CAPRICORN;
  }
  if (BinInt::ltb(deg,
                  Z::zpos(Positive::xo(Positive::xi(
                      Positive::xo(Positive::xi(Positive::xo(Positive::xo(
                          Positive::xi(Positive::xo(Positive::xh()))))))))))) {
    return ZodiacSign::AQUARIUS;
  }
  return ZodiacSign::PISCES;
}

uint64_t EpochCellGlyphTraceCase::eclipse_category_code(
    EpochCellGlyphTraceCase::EclipseCategory c) {
  switch (c) {
  case EclipseCategory::EC_TOTALLUNAR: {
    return 0;
  }
  case EclipseCategory::EC_PARTIALLUNAR: {
    return 1;
  }
  case EclipseCategory::EC_TOTALSOLAR: {
    return 2;
  }
  case EclipseCategory::EC_ANNULARSOLAR: {
    return 3;
  }
  case EclipseCategory::EC_PARTIALSOLAR: {
    return 4;
  }
  default:
    std::unreachable();
  }
}

uint64_t
EpochCellGlyphTraceCase::glyph_code(EpochCellGlyphTraceCase::DialGlyph g) {
  switch (g) {
  case DialGlyph::GLYPH_SIGMA: {
    return 0;
  }
  case DialGlyph::GLYPH_ETA: {
    return 1;
  }
  case DialGlyph::GLYPH_SIGMATOTAL: {
    return 2;
  }
  case DialGlyph::GLYPH_ETAANNULAR: {
    return 3;
  }
  case DialGlyph::GLYPH_EMPTY: {
    return 4;
  }
  default:
    std::unreachable();
  }
}

bool EpochCellGlyphTraceCase::category_matches_glyph(
    EpochCellGlyphTraceCase::EclipseCategory cat,
    EpochCellGlyphTraceCase::DialGlyph g) {
  switch (cat) {
  case EclipseCategory::EC_TOTALLUNAR: {
    switch (g) {
    case DialGlyph::GLYPH_SIGMA: {
      return true;
    }
    case DialGlyph::GLYPH_SIGMATOTAL: {
      return true;
    }
    default: {
      return false;
    }
    }
    break;
  }
  case EclipseCategory::EC_PARTIALLUNAR: {
    switch (g) {
    case DialGlyph::GLYPH_SIGMA: {
      return true;
    }
    default: {
      return false;
    }
    }
    break;
  }
  case EclipseCategory::EC_ANNULARSOLAR: {
    switch (g) {
    case DialGlyph::GLYPH_ETA: {
      return true;
    }
    case DialGlyph::GLYPH_ETAANNULAR: {
      return true;
    }
    default: {
      return false;
    }
    }
    break;
  }
  default: {
    switch (g) {
    case DialGlyph::GLYPH_ETA: {
      return true;
    }
    default: {
      return false;
    }
    }
  }
  }
}

EpochCellGlyphTraceCase::DialGlyph
EpochCellGlyphTraceCase::glyph_at_cell(const Z &cell) {
  if (BinInt::eqb(cell, Z::z0())) {
    return DialGlyph::GLYPH_SIGMATOTAL;
  }
  if (BinInt::eqb(cell, Z::zpos(Positive::xo(Positive::xi(Positive::xh()))))) {
    return DialGlyph::GLYPH_SIGMA;
  }
  if (BinInt::eqb(cell, Z::zpos(Positive::xo(
                            Positive::xo(Positive::xi(Positive::xh())))))) {
    return DialGlyph::GLYPH_ETA;
  }
  if (BinInt::eqb(cell, Z::zpos(Positive::xi(Positive::xo(
                            Positive::xo(Positive::xo(Positive::xh()))))))) {
    return DialGlyph::GLYPH_SIGMA;
  }
  return DialGlyph::GLYPH_EMPTY;
}

uint64_t EpochCellGlyphTraceCase::count_total_lunar(
    const List<EpochCellGlyphTraceCase::HistoricalEclipse> &es) {
  if (std::holds_alternative<
          List<EpochCellGlyphTraceCase::HistoricalEclipse>::Nil>(es.v())) {
    return 0;
  } else {
    const auto &[eclipse, rest] = std::get<
        List<EpochCellGlyphTraceCase::HistoricalEclipse>::Cons>(es.v());
    uint64_t count_here = [&]() {
      switch (eclipse.he_category) {
      case EclipseCategory::EC_TOTALLUNAR: {
        return UINT64_C(1);
      }
      default: {
        return UINT64_C(0);
      }
      }
    }();
    return count_here + count_total_lunar(*rest);
  }
}

uint64_t EpochCellGlyphTraceCase::count_visible_total_lunar(
    const List<EpochCellGlyphTraceCase::HistoricalEclipse> &es) {
  if (std::holds_alternative<
          List<EpochCellGlyphTraceCase::HistoricalEclipse>::Nil>(es.v())) {
    return 0;
  } else {
    const auto &[eclipse, rest] = std::get<
        List<EpochCellGlyphTraceCase::HistoricalEclipse>::Cons>(es.v());
    uint64_t count_here = [&]() {
      switch (eclipse.he_category) {
      case EclipseCategory::EC_TOTALLUNAR: {
        if (eclipse.he_visible_mediterranean) {
          return UINT64_C(1);
        }
        return UINT64_C(0);
      }
      default: {
        return UINT64_C(0);
      }
      }
    }();
    return count_here + count_visible_total_lunar(*rest);
  }
}

uint64_t EpochCellGlyphTraceCase::visible_series_checksum(
    const List<EpochCellGlyphTraceCase::HistoricalEclipse> &es) {
  if (std::holds_alternative<
          List<EpochCellGlyphTraceCase::HistoricalEclipse>::Nil>(es.v())) {
    return 0;
  } else {
    const auto &[eclipse, rest] = std::get<
        List<EpochCellGlyphTraceCase::HistoricalEclipse>::Cons>(es.v());
    uint64_t term;
    if (eclipse.he_visible_mediterranean) {
      term = BinInt::to_nat(BinInt::abs(eclipse.he_saros_series));
    } else {
      term = 0;
    }
    return term + visible_series_checksum(*rest);
  }
}

Z EpochCellGlyphTraceCase::months_from_epoch(
    const Z &epoch_year, const Z &eclipse_year, const Z &epoch_month,
    const Z &eclipse_month) {
  Z year_diff = BinInt::sub(epoch_year, eclipse_year);
  return BinInt::add(
      BinInt::mul(year_diff, Z::zpos(Positive::xo(
                                 Positive::xo(Positive::xi(Positive::xh()))))),
      BinInt::sub(eclipse_month, epoch_month));
}

Z EpochCellGlyphTraceCase::saros_cell(
    const Z &epoch_year, const Z &epoch_month,
    const EpochCellGlyphTraceCase::HistoricalEclipse &e) {
  return BinInt::modulo(
      months_from_epoch(epoch_year, e.he_year, epoch_month, e.he_month),
      Z::zpos(Positive::xi(Positive::xi(Positive::xi(Positive::xi(
          Positive::xi(Positive::xo(Positive::xi(Positive::xh())))))))));
}

Z EpochCellGlyphTraceCase::saros_dial_at_month(const Z &start_cell,
                                               const Z &months) {
  return BinInt::modulo(
      BinInt::add(start_cell, months),
      Z::zpos(Positive::xi(Positive::xi(Positive::xi(Positive::xi(
          Positive::xi(Positive::xo(Positive::xi(Positive::xh())))))))));
}

EpochCellGlyphTraceCase::EpochReading
EpochCellGlyphTraceCase::build_epoch_reading(
    const Z &epoch_year, const Z &epoch_month,
    const EpochCellGlyphTraceCase::HistoricalEclipse &e) {
  Z cell = saros_cell(epoch_year, epoch_month, e);
  return EpochReading{state_at_cell(cell), e, cell, glyph_at_cell(cell)};
}

bool EpochCellGlyphTraceCase::reading_matches(
    const EpochCellGlyphTraceCase::EpochReading &reading) {
  return category_matches_glyph(reading.reading_eclipse.he_category,
                                reading.reading_glyph);
}

uint64_t EpochCellGlyphTraceCase::reading_phase_code(
    const EpochCellGlyphTraceCase::EpochReading &reading) {
  return phase_code(predict_moon_phase_from_state(reading.reading_state));
}

uint64_t EpochCellGlyphTraceCase::reading_zodiac_code(
    const EpochCellGlyphTraceCase::EpochReading &reading) {
  return zodiac_code(predict_zodiac_sign(reading.reading_state));
}

uint64_t EpochCellGlyphTraceCase::phase_code_after_steps(uint64_t n) {
  return phase_code(predict_moon_phase_from_state(step_n(n, initial_state)));
}

uint64_t EpochCellGlyphTraceCase::zodiac_code_after_steps(uint64_t n) {
  return zodiac_code(predict_zodiac_sign(step_n(n, initial_state)));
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

bool QArith_base::Qle_bool(const Q &x, const Q &y) {
  return BinInt::leb(BinInt::mul(x.Qnum, Z::zpos(y.Qden)),
                     BinInt::mul(y.Qnum, Z::zpos(x.Qden)));
}
