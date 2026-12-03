#include "reduced_call_closed_base_case.h"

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

Positive Pos::of_succ_nat(uint64_t n) {
  if (n == 0) {
    return Positive::xh();
  }
  uint64_t x = n - 1;
  return succ(of_succ_nat(x));
}

Z BinInt::of_nat(uint64_t n) {
  if (n == 0) {
    return Z::z0();
  }
  uint64_t n0 = n - 1;
  return Z::zpos(Pos::of_succ_nat(n0));
}

uint64_t
ReducedCallClosedBaseCase::mt_obs(const ReducedCallClosedBaseCase::mterm &t0) {
  if (std::holds_alternative<ReducedCallClosedBaseCase::mterm::MLit>(t0.v())) {
    const auto &[n] = std::get<ReducedCallClosedBaseCase::mterm::MLit>(t0.v());
    return n;
  } else {
    const auto &[a, l] =
        std::get<ReducedCallClosedBaseCase::mterm::MAdd>(t0.v());
    auto add1 = mt_obs(*a) * 5 + ml_obs(*l);
    return add1 % UINT64_C(10007);
  }
}

uint64_t
ReducedCallClosedBaseCase::ml_obs(const ReducedCallClosedBaseCase::mlist &l) {
  if (std::holds_alternative<ReducedCallClosedBaseCase::mlist::MNil>(l.v())) {
    return 1;
  }
  const auto &[t0, r] =
      std::get<ReducedCallClosedBaseCase::mlist::MCons>(l.v());
  auto add1 = mt_obs(*t0) * 3 + ml_obs(*r);
  return add1 % UINT64_C(10007);
}

int64_t ReducedCallClosedBaseCase::n2i(uint64_t n) {
  return Uint63Axioms::of_Z(BinInt::of_nat(n));
}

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
