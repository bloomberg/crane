#include "rank2_obj_member_nt5.h"

Positive Pos::succ(const Positive &x) {
  if (std::holds_alternative<typename Positive::XI>(x.v())) {
    const auto &[a0] = std::get<typename Positive::XI>(x.v());
    return Positive::xo(succ(*a0));
  } else if (std::holds_alternative<typename Positive::XO>(x.v())) {
    const auto &[a0] = std::get<typename Positive::XO>(x.v());
    return Positive::xi(crane::shared_child(a0));
  } else {
    return Positive::xo(Positive::xh());
  }
}

Positive Pos::pred_double(const Positive &x) {
  if (std::holds_alternative<typename Positive::XI>(x.v())) {
    const auto &[a0] = std::get<typename Positive::XI>(x.v());
    return Positive::xi(Positive::xo(crane::shared_child(a0)));
  } else if (std::holds_alternative<typename Positive::XO>(x.v())) {
    const auto &[a0] = std::get<typename Positive::XO>(x.v());
    return Positive::xi(pred_double(*a0));
  } else {
    return Positive::xh();
  }
}

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

Positive Pos::of_succ_nat(uint64_t n) {
  if (n <= 0) {
    return Positive::xh();
  }
  uint64_t x = n - 1;
  return succ(of_succ_nat(x));
}

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<typename Z::Zpos>(z.v())) {
    const auto &[a0] = std::get<typename Z::Zpos>(z.v());
    return Pos::to_nat(a0);
  } else {
    return 0;
  }
}

Z BinInt::of_nat(uint64_t n) {
  if (n <= 0) {
    return Z::z0();
  }
  uint64_t n0 = n - 1;
  return Z::zpos(Pos::of_succ_nat(n0));
}

Z BinInt::abs(const Z &z) {
  if (std::holds_alternative<typename Z::Z0>(z.v())) {
    return Z::z0();
  } else if (std::holds_alternative<typename Z::Zpos>(z.v())) {
    const auto &[a0] = std::get<typename Z::Zpos>(z.v());
    return Z::zpos(a0);
  } else {
    const auto &[a0] = std::get<typename Z::Zneg>(z.v());
    return Z::zpos(a0);
  }
}

Z IntDef::double_(const Z &x) {
  if (std::holds_alternative<typename Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<typename Z::Zpos>(x.v())) {
    const auto &[a0] = std::get<typename Z::Zpos>(x.v());
    return Z::zpos(Positive::xo(a0));
  } else {
    const auto &[a0] = std::get<typename Z::Zneg>(x.v());
    return Z::zneg(Positive::xo(a0));
  }
}

Z IntDef::succ_double(const Z &x) {
  if (std::holds_alternative<typename Z::Z0>(x.v())) {
    return Z::zpos(Positive::xh());
  } else if (std::holds_alternative<typename Z::Zpos>(x.v())) {
    const auto &[a0] = std::get<typename Z::Zpos>(x.v());
    return Z::zpos(Positive::xi(a0));
  } else {
    const auto &[a0] = std::get<typename Z::Zneg>(x.v());
    return Z::zneg(Pos::pred_double(a0));
  }
}

Rank2ObjMemberNt5::stream Rank2ObjMemberNt5::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename Rank2ObjMemberNt5::stream::SCons {
        return {n, sconst(n)};
      });
}

Rank2ObjMemberNt5::stream Rank2ObjMemberNt5::sfrom(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename Rank2ObjMemberNt5::stream::SCons {
        return {n, sfrom((n + 1))};
      });
}

Rank2ObjMemberNt5::stream
Rank2ObjMemberNt5::smap(const crane::fn<uint64_t(uint64_t)> &f,
                        const Rank2ObjMemberNt5::stream &s) {
  const auto &[a0, a1] =
      std::get<typename Rank2ObjMemberNt5::stream::SCons>(s.v());
  return stream::lazy_(
      [=,
       f = f]() mutable -> typename Rank2ObjMemberNt5::stream::SCons {
        return {f(a0), smap(f, a1)};
      });
}

List<uint64_t> Rank2ObjMemberNt5::stake(uint64_t k,
                                        const Rank2ObjMemberNt5::stream &s) {
  if (k <= 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[a0, a1] =
      std::get<typename Rank2ObjMemberNt5::stream::SCons>(s.v());
  return List<uint64_t>::cons(a0, stake(k_, a1));
}

uint64_t Rank2ObjMemberNt5::shd(const Rank2ObjMemberNt5::stream &s) {
  const auto &[a0, _] =
      std::get<typename Rank2ObjMemberNt5::stream::SCons>(s.v());
  return a0;
}

Rank2ObjMemberNt5::st<std::monostate> Rank2ObjMemberNt5::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

Rank2ObjMemberNt5::stream
Rank2ObjMemberNt5::stl(const Rank2ObjMemberNt5::stream &s) {
  const auto &[_, a1] =
      std::get<typename Rank2ObjMemberNt5::stream::SCons>(s.v());
  return a1;
}

uint64_t Rank2ObjMemberNt5::mt_obs(const Rank2ObjMemberNt5::mterm &t) {
  if (std::holds_alternative<typename Rank2ObjMemberNt5::mterm::MLit>(t.v())) {
    const auto &[a0] = std::get<typename Rank2ObjMemberNt5::mterm::MLit>(t.v());
    return a0;
  } else {
    const auto &[a0, a1] =
        std::get<typename Rank2ObjMemberNt5::mterm::MAdd>(t.v());
    auto _once1 = mt_obs(*a0) * 5 + ml_obs(*a1);
    return _once1 % UINT64_C(10007);
  }
}

uint64_t Rank2ObjMemberNt5::ml_obs(const Rank2ObjMemberNt5::mlist &l) {
  if (std::holds_alternative<typename Rank2ObjMemberNt5::mlist::MNil>(l.v())) {
    return 1;
  } else {
    const auto &[a0, a1] =
        std::get<typename Rank2ObjMemberNt5::mlist::MCons>(l.v());
    auto _once1 = mt_obs(*a0) * 3 + ml_obs(*a1);
    return _once1 % UINT64_C(10007);
  }
}

uint64_t Rank2ObjMemberNt5::r7_obs(const Rank2ObjMemberNt5::big7 &r) {
  auto _once1 =
      r.r7a + (r.r7b ? UINT64_C(100) : UINT64_C(0)) +
      r.r7c.template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0)) *
      UINT64_C(3) +
      [&]() -> uint64_t {
        if (r.r7d.has_value()) {
          const uint64_t &n = *r.r7d;
          return n * 7 + 1;
        } else {
          return 0;
        }
      }() + BinInt::to_nat(BinInt::abs(r.r7e)) * 11 + r.r7f.px * UINT64_C(13) +
       r.r7g.tree_obs();
  return _once1 % UINT64_C(10007);
}

uint64_t Rank2ObjMemberNt5::i2n(int64_t i) {
  return BinInt::to_nat(Uint63Axioms::to_Z(i));
}

int64_t Rank2ObjMemberNt5::n2i(uint64_t n) {
  return Uint63Axioms::of_Z(BinInt::of_nat(n));
}

uint64_t Rank2ObjMemberNt5::b2n(bool b) {
  if (b) {
    return 1;
  }
  return 0;
}

bool Uint63Axioms::is_zero(int64_t i) { return i == INT64_C(0); }

bool Uint63Axioms::is_even(int64_t i) {
  return Uint63Axioms::is_zero(i & INT64_C(1));
}

Z Uint63Axioms::to_Z_rec(uint64_t n, int64_t i) {
  if (n <= 0) {
    return Z::z0();
  }
  uint64_t n0 = n - 1;
  if (Uint63Axioms::is_even(i)) {
    return IntDef::double_(Uint63Axioms::to_Z_rec(
        n0, static_cast<int64_t>(static_cast<uint64_t>(i) >> 1)));
  }
  return IntDef::succ_double(Uint63Axioms::to_Z_rec(
      n0, static_cast<int64_t>(static_cast<uint64_t>(i) >> 1)));
}

Z Uint63Axioms::to_Z(int64_t x0_) {
  return Uint63Axioms::to_Z_rec(Uint63Axioms::size, x0_);
}

int64_t Uint63Axioms::of_pos_rec(uint64_t n, const Positive &p) {
  if (n <= 0) {
    return INT64_C(0);
  }
  uint64_t n0 = n - 1;
  if (std::holds_alternative<typename Positive::XI>(p.v())) {
    const auto &[a0] = std::get<typename Positive::XI>(p.v());
    return static_cast<int64_t>(
        (static_cast<uint64_t>(Uint63Axioms::of_pos_rec(n0, *a0)) << 1) &
        UINT64_C(9223372036854775807)) |
           INT64_C(1);
  } else if (std::holds_alternative<typename Positive::XO>(p.v())) {
    const auto &[a0] = std::get<typename Positive::XO>(p.v());
    return static_cast<int64_t>(
        (static_cast<uint64_t>(Uint63Axioms::of_pos_rec(n0, *a0)) << 1) &
        UINT64_C(9223372036854775807));
  } else {
    return INT64_C(1);
  }
}

int64_t Uint63Axioms::of_pos(const Positive &x0_) {
  return Uint63Axioms::of_pos_rec(Uint63Axioms::size, x0_);
}

int64_t Uint63Axioms::of_Z(const Z &z) {
  if (std::holds_alternative<typename Z::Z0>(z.v())) {
    return INT64_C(0);
  } else if (std::holds_alternative<typename Z::Zpos>(z.v())) {
    const auto &[a0] = std::get<typename Z::Zpos>(z.v());
    return Uint63Axioms::of_pos(a0);
  } else {
    const auto &[a0] = std::get<typename Z::Zneg>(z.v());
    return static_cast<int64_t>(
        (0 - static_cast<uint64_t>(Uint63Axioms::of_pos(a0))) &
        UINT64_C(9223372036854775807));
  }
}
