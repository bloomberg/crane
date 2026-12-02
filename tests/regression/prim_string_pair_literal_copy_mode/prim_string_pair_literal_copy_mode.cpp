#include "prim_string_pair_literal_copy_mode.h"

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
      UINT64_C(1));
}

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Pos::to_nat(p);
  } else {
    return 0;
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

std::string PrimStringPairLiteralCopyMode::first(uint64_t) {
  std::string p = "ab";
  return p;
}

std::string PrimStringPairLiteralCopyMode::of_sum(uint64_t) {
  std::string p = "cd";
  return p;
}

std::string PrimStringPairLiteralCopyMode::of_list(uint64_t) {
  std::string h = "e";
  List<std::string> l = List<std::string>::cons("f", List<std::string>::nil());
  if (std::holds_alternative<List<std::string>::Nil>(l.v_mut())) {
    return h;
  } else {
    auto &[h0, _] = std::get<List<std::string>::Cons>(l.v_mut());
    return std::move(h0);
  }
}

uint64_t PrimStringPairLiteralCopyMode::len(uint64_t n) {
  return BinInt::to_nat(Uint63Axioms::to_Z(
      static_cast<int64_t>(std::string_view{first(n)}.size())));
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
