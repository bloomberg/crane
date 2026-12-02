#include "typed_fit_scrutinee_let.h"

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

uint64_t TypedFitScrutineeLet::on_t3(bool b, uint64_t n) {
  auto &&_sv = [&]() -> TypedFitScrutineeLet::t3 {
    if (b) {
      return t3::a();
    }
    uint64_t k = n + 1;
    return t3::b(k);
  }();
  if (std::holds_alternative<TypedFitScrutineeLet::t3::A>(_sv.v())) {
    return 0;
  } else {
    return 1;
  }
}

uint64_t TypedFitScrutineeLet::on_z(bool b, uint64_t n) {
  auto &&_sv = [&]() -> Z {
    if (b) {
      return Z::z0();
    }
    uint64_t k = n + 1;
    return BinInt::of_nat(k);
  }();
  if (std::holds_alternative<Z::Z0>(_sv.v())) {
    return 0;
  } else {
    return 1;
  }
}
