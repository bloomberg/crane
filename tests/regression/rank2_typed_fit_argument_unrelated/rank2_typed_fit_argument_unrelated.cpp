#include "rank2_typed_fit_argument_unrelated.h"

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

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      1);
}

Positive Pos::of_succ_nat(uint64_t n) {
  if (n == 0) {
    return Positive::xh();
  }
  uint64_t x = n - 1;
  return succ(of_succ_nat(x));
}

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Pos::to_nat(p);
  } else {
    return 0;
  }
}

Z BinInt::of_nat(uint64_t n) {
  if (n == 0) {
    return Z::z0();
  }
  uint64_t n0 = n - 1;
  return Z::zpos(Pos::of_succ_nat(n0));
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

Z IntDef::double_(const Z &x) {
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

Z IntDef::succ_double(const Z &x) {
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

Rank2TypedFitArgumentUnrelated::stream
Rank2TypedFitArgumentUnrelated::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> Rank2TypedFitArgumentUnrelated::stream::SCons {
        return {n, sconst(n)};
      });
}

Rank2TypedFitArgumentUnrelated::stream
Rank2TypedFitArgumentUnrelated::sfrom(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> Rank2TypedFitArgumentUnrelated::stream::SCons {
        return {n, sfrom(n + 1)};
      });
}

Rank2TypedFitArgumentUnrelated::stream Rank2TypedFitArgumentUnrelated::smap(
    const crane::fn<uint64_t(uint64_t)> &f,
    const Rank2TypedFitArgumentUnrelated::stream &s) {
  const auto &[x, r] =
      std::get<Rank2TypedFitArgumentUnrelated::stream::SCons>(s.v());
  return stream::lazy_(
      [=, f = f]() mutable -> Rank2TypedFitArgumentUnrelated::stream::SCons {
        return {f(x), smap(f, r)};
      });
}

List<uint64_t> Rank2TypedFitArgumentUnrelated::stake(
    uint64_t k, const Rank2TypedFitArgumentUnrelated::stream &s) {
  if (k == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[x, r] =
      std::get<Rank2TypedFitArgumentUnrelated::stream::SCons>(s.v());
  return List<uint64_t>::cons(x, stake(k_, r));
}

uint64_t Rank2TypedFitArgumentUnrelated::shd(
    const Rank2TypedFitArgumentUnrelated::stream &s) {
  const auto &[x, _] =
      std::get<Rank2TypedFitArgumentUnrelated::stream::SCons>(s.v());
  return x;
}

Rank2TypedFitArgumentUnrelated::st<std::monostate>
Rank2TypedFitArgumentUnrelated::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

Rank2TypedFitArgumentUnrelated::stream Rank2TypedFitArgumentUnrelated::stl(
    const Rank2TypedFitArgumentUnrelated::stream &s) {
  const auto &[_, r] =
      std::get<Rank2TypedFitArgumentUnrelated::stream::SCons>(s.v());
  return r;
}

uint64_t Rank2TypedFitArgumentUnrelated::mt_obs(
    const Rank2TypedFitArgumentUnrelated::mterm &t) {
  if (std::holds_alternative<Rank2TypedFitArgumentUnrelated::mterm::MLit>(t.v())) {
    const auto &[n] =
        std::get<Rank2TypedFitArgumentUnrelated::mterm::MLit>(t.v());
    return n;
  } else {
    const auto &[a, l] =
        std::get<Rank2TypedFitArgumentUnrelated::mterm::MAdd>(t.v());
    return (mt_obs(*a) * 5 + ml_obs(*l)) % 10007;
  }
}

uint64_t Rank2TypedFitArgumentUnrelated::ml_obs(
    const Rank2TypedFitArgumentUnrelated::mlist &l) {
  if (std::holds_alternative<Rank2TypedFitArgumentUnrelated::mlist::MNil>(l.v())) {
    return 1;
  }
  const auto &[t, r] =
      std::get<Rank2TypedFitArgumentUnrelated::mlist::MCons>(l.v());
  return (mt_obs(*t) * 3 + ml_obs(*r)) % 10007;
}

uint64_t Rank2TypedFitArgumentUnrelated::r7_obs(
    const Rank2TypedFitArgumentUnrelated::big7 &r) {
  return (r.r7a + (r.r7b ? UINT64_C(100) : UINT64_C(0)) +
          r.r7c.template fold_left<uint64_t>(
              [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
              UINT64_C(0)) *
          UINT64_C(3) +
          [&]() -> uint64_t {
            if (r.r7d.has_value()) {
              const uint64_t &n = *r.r7d;
              return n * UINT64_C(7) + UINT64_C(1);
            }
            return 0;
          }() +
          BinInt::to_nat(BinInt::abs(r.r7e)) * 11 + r.r7f.px * 13 +
          r.r7g.tree_obs()) %
         UINT64_C(10007);
}

uint64_t Rank2TypedFitArgumentUnrelated::i2n(int64_t i) {
  return BinInt::to_nat(Uint63Axioms::to_Z(i));
}

int64_t Rank2TypedFitArgumentUnrelated::n2i(uint64_t n) {
  return Uint63Axioms::of_Z(BinInt::of_nat(n));
}

uint64_t Rank2TypedFitArgumentUnrelated::b2n(bool b) {
  if (b) {
    return 1;
  }
  return 0;
}

bool Uint63Axioms::is_zero(int64_t i) { return i == INT64_C(0); }

bool Uint63Axioms::is_even(int64_t i) { return is_zero(i & INT64_C(1)); }

Z Uint63Axioms::to_Z_rec(uint64_t n, int64_t i) {
  if (n == 0) {
    return Z::z0();
  }
  uint64_t n0 = n - 1;
  return is_even(i)
      ? IntDef::double_(
            to_Z_rec(n0, static_cast<int64_t>(static_cast<uint64_t>(i) >> 1)))
      : IntDef::succ_double(
            to_Z_rec(n0, static_cast<int64_t>(static_cast<uint64_t>(i) >> 1)));
}

Z Uint63Axioms::to_Z(int64_t i) { return to_Z_rec(size, i); }

int64_t Uint63Axioms::of_pos_rec(uint64_t n, const Positive &p) {
  if (n == 0) {
    return INT64_C(0);
  }
  uint64_t n0 = n - 1;
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    return static_cast<int64_t>(
        (static_cast<uint64_t>(of_pos_rec(n0, *p0)) << 1) &
        UINT64_C(9223372036854775807)) |
           INT64_C(1);
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    return static_cast<int64_t>(
        (static_cast<uint64_t>(of_pos_rec(n0, *p0)) << 1) &
        UINT64_C(9223372036854775807));
  } else {
    return INT64_C(1);
  }
}

int64_t Uint63Axioms::of_pos(const Positive &p) { return of_pos_rec(size, p); }

int64_t Uint63Axioms::of_Z(const Z &z) {
  if (std::holds_alternative<Z::Z0>(z.v())) {
    return INT64_C(0);
  } else if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return of_pos(p);
  } else {
    const auto &[p] = std::get<Z::Zneg>(z.v());
    return static_cast<int64_t>((0 - static_cast<uint64_t>(of_pos(p))) &
                                UINT64_C(9223372036854775807));
  }
}
