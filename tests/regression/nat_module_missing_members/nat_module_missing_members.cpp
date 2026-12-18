#include "nat_module_missing_members.h"

Uint Little::succ(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::d1(Uint::nil());
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d1(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d2(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d3(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d4(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d5(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::d6(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::d7(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::d8(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d9(crane::shared_child(d0));
  } else {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::d0(succ(*d0));
  }
}

Uint0 Coq_Little::succ(const Uint0 &d) {
  if (std::holds_alternative<Uint0::Nil0>(d.v())) {
    return Uint0::d11(Uint0::nil0());
  } else if (std::holds_alternative<Uint0::D10>(d.v())) {
    const auto &[d0] = std::get<Uint0::D10>(d.v());
    return Uint0::d11(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D11>(d.v())) {
    const auto &[d0] = std::get<Uint0::D11>(d.v());
    return Uint0::d12(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D12>(d.v())) {
    const auto &[d0] = std::get<Uint0::D12>(d.v());
    return Uint0::d13(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D13>(d.v())) {
    const auto &[d0] = std::get<Uint0::D13>(d.v());
    return Uint0::d14(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D14>(d.v())) {
    const auto &[d0] = std::get<Uint0::D14>(d.v());
    return Uint0::d15(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D15>(d.v())) {
    const auto &[d0] = std::get<Uint0::D15>(d.v());
    return Uint0::d16(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D16>(d.v())) {
    const auto &[d0] = std::get<Uint0::D16>(d.v());
    return Uint0::d17(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D17>(d.v())) {
    const auto &[d0] = std::get<Uint0::D17>(d.v());
    return Uint0::d18(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D18>(d.v())) {
    const auto &[d0] = std::get<Uint0::D18>(d.v());
    return Uint0::d19(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::D19>(d.v())) {
    const auto &[d0] = std::get<Uint0::D19>(d.v());
    return Uint0::da(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::Da>(d.v())) {
    const auto &[d0] = std::get<Uint0::Da>(d.v());
    return Uint0::db(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::Db>(d.v())) {
    const auto &[d0] = std::get<Uint0::Db>(d.v());
    return Uint0::dc(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dc>(d.v());
    return Uint0::dd(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dd>(d.v());
    return Uint0::de(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint0::De>(d.v())) {
    const auto &[d0] = std::get<Uint0::De>(d.v());
    return Uint0::df(crane::shared_child(d0));
  } else {
    const auto &[d0] = std::get<Uint0::Df>(d.v());
    return Uint0::d10(succ(*d0));
  }
}

uint64_t Nat::succ(uint64_t x) { return x + 1; }

uint64_t Nat::pred(uint64_t eta0_) {
  return crane::saturating_sub(eta0_, UINT64_C(1));
}

uint64_t Nat::add(uint64_t eta0_, uint64_t eta1_) { return eta0_ + eta1_; }

uint64_t Nat::double_(uint64_t eta0_) { return eta0_ + eta0_; }

uint64_t Nat::mul(uint64_t eta0_, uint64_t eta1_) { return eta0_ * eta1_; }

uint64_t Nat::sub(uint64_t eta0_, uint64_t eta1_) {
  return crane::saturating_sub(eta0_, eta1_);
}

bool Nat::eqb(uint64_t eta0_, uint64_t eta1_) { return eta0_ == eta1_; }

bool Nat::leb(uint64_t eta0_, uint64_t eta1_) { return eta0_ <= eta1_; }

bool Nat::ltb(uint64_t eta0_, uint64_t eta1_) { return eta0_ < eta1_; }

Comparison Nat::compare(uint64_t eta0_, uint64_t eta1_) {
  return eta0_ < eta1_ ? Comparison::LT
                       : (eta1_ < eta0_ ? Comparison::GT : Comparison::EQ);
}

uint64_t Nat::max(uint64_t eta0_, uint64_t eta1_) {
  return std::max(eta0_, eta1_);
}

uint64_t Nat::min(uint64_t eta0_, uint64_t eta1_) {
  return std::min(eta0_, eta1_);
}

bool Nat::even(uint64_t n) {
  if (n == 0) {
    return true;
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    return false;
  }
  uint64_t n_ = n0 - 1;
  return even(n_);
}

bool Nat::odd(uint64_t n) { return !even(n); }

uint64_t Nat::pow(uint64_t n, uint64_t m) {
  if (m == 0) {
    return 1;
  }
  uint64_t m0 = m - 1;
  return n * pow(n, m0);
}

uint64_t Nat::tail_add(uint64_t n, uint64_t m) {
  if (n == 0) {
    return m;
  }
  uint64_t n0 = n - 1;
  return tail_add(n0, m + 1);
}

uint64_t Nat::tail_addmul(uint64_t r, uint64_t n, uint64_t m) {
  if (n == 0) {
    return r;
  }
  uint64_t n0 = n - 1;
  return tail_addmul(tail_add(m, r), n0, m);
}

uint64_t Nat::tail_mul(uint64_t n, uint64_t m) { return tail_addmul(0, n, m); }

uint64_t Nat::of_uint_acc(const Uint &d, uint64_t acc) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return acc;
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1);
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1 + 1);
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return of_uint_acc(*d0, tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
  } else {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return of_uint_acc(*d0,
                       tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
  }
}

uint64_t Nat::of_uint(const Uint &d) { return of_uint_acc(d, 0); }

uint64_t Nat::of_hex_uint_acc(const Uint0 &d, uint64_t acc) {
  if (std::holds_alternative<Uint0::Nil0>(d.v())) {
    return acc;
  } else if (std::holds_alternative<Uint0::D10>(d.v())) {
    const auto &[d0] = std::get<Uint0::D10>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc));
  } else if (std::holds_alternative<Uint0::D11>(d.v())) {
    const auto &[d0] = std::get<Uint0::D11>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1);
  } else if (std::holds_alternative<Uint0::D12>(d.v())) {
    const auto &[d0] = std::get<Uint0::D12>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1);
  } else if (std::holds_alternative<Uint0::D13>(d.v())) {
    const auto &[d0] = std::get<Uint0::D13>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::D14>(d.v())) {
    const auto &[d0] = std::get<Uint0::D14>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::D15>(d.v())) {
    const auto &[d0] = std::get<Uint0::D15>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::D16>(d.v())) {
    const auto &[d0] = std::get<Uint0::D16>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::D17>(d.v())) {
    const auto &[d0] = std::get<Uint0::D17>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::D18>(d.v())) {
    const auto &[d0] = std::get<Uint0::D18>(d.v());
    return of_hex_uint_acc(*d0,
                           tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::D19>(d.v())) {
    const auto &[d0] = std::get<Uint0::D19>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                                1 + 1);
  } else if (std::holds_alternative<Uint0::Da>(d.v())) {
    const auto &[d0] = std::get<Uint0::Da>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                                1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::Db>(d.v())) {
    const auto &[d0] = std::get<Uint0::Db>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                                1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dc>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                                1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint0::Dd>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                                1 + 1 + 1 + 1 + 1 + 1);
  } else if (std::holds_alternative<Uint0::De>(d.v())) {
    const auto &[d0] = std::get<Uint0::De>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                                1 + 1 + 1 + 1 + 1 + 1 + 1);
  } else {
    const auto &[d0] = std::get<Uint0::Df>(d.v());
    return of_hex_uint_acc(*d0, tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                                1 + 1 + 1 + 1 + 1 + 1 + 1 + 1);
  }
}

uint64_t Nat::of_hex_uint(const Uint0 &d) { return of_hex_uint_acc(d, 0); }

uint64_t Nat::of_num_uint(const Uint1 &d) {
  if (std::holds_alternative<Uint1::UIntDecimal>(d.v())) {
    const auto &[d0] = std::get<Uint1::UIntDecimal>(d.v());
    return of_uint(d0);
  } else {
    const auto &[d0] = std::get<Uint1::UIntHexadecimal>(d.v());
    return of_hex_uint(d0);
  }
}

Uint Nat::to_little_uint(uint64_t n, Uint acc) {
  if (n == 0) {
    return acc;
  }
  uint64_t n0 = n - 1;
  return to_little_uint(n0, Little::succ(acc));
}

Uint Nat::to_uint(uint64_t n) {
  return to_little_uint(n, Uint::d0(Uint::nil())).rev();
}

Uint0 Nat::to_little_hex_uint(uint64_t n, Uint0 acc) {
  if (n == 0) {
    return acc;
  }
  uint64_t n0 = n - 1;
  return to_little_hex_uint(n0, Coq_Little::succ(acc));
}

Uint0 Nat::to_hex_uint(uint64_t n) {
  return to_little_hex_uint(n, Uint0::d10(Uint0::nil0())).rev0();
}

Uint1 Nat::to_num_uint(uint64_t n) { return Uint1::uintdecimal(to_uint(n)); }

Uint1 Nat::to_num_hex_uint(uint64_t n) {
  return Uint1::uinthexadecimal(to_hex_uint(n));
}

std::optional<uint64_t> Nat::of_int(const Signed_int &d) {
  auto &&_sv = d.norm();
  if (std::holds_alternative<Signed_int::Neg>(_sv.v())) {
    return std::optional<uint64_t>();
  } else {
    const auto &[u] = std::get<Signed_int::Pos>(_sv.v());
    return std::make_optional<uint64_t>(of_uint(u));
  }
}

std::optional<uint64_t> Nat::of_hex_int(const Signed_int0 &d) {
  auto &&_sv = d.norm0();
  if (std::holds_alternative<Signed_int0::Neg0>(_sv.v())) {
    return std::optional<uint64_t>();
  } else {
    const auto &[u] = std::get<Signed_int0::Pos0>(_sv.v());
    return std::make_optional<uint64_t>(of_hex_uint(u));
  }
}

std::optional<uint64_t> Nat::of_num_int(const Signed_int1 &d) {
  if (std::holds_alternative<Signed_int1::IntDecimal>(d.v())) {
    const auto &[d0] = std::get<Signed_int1::IntDecimal>(d.v());
    return of_int(d0);
  } else {
    const auto &[d0] = std::get<Signed_int1::IntHexadecimal>(d.v());
    return of_hex_int(d0);
  }
}

Signed_int Nat::to_int(uint64_t n) { return Signed_int::pos(to_uint(n)); }

Signed_int0 Nat::to_hex_int(uint64_t n) {
  return Signed_int0::pos0(to_hex_uint(n));
}

Signed_int1 Nat::to_num_int(uint64_t n) {
  return Signed_int1::intdecimal(to_int(n));
}

std::pair<uint64_t, uint64_t> Nat::divmod(uint64_t x, uint64_t y, uint64_t q,
                                          uint64_t u) {
  if (x == 0) {
    return std::make_pair(q, u);
  }
  uint64_t x_ = x - 1;
  if (u == 0) {
    return divmod(x_, y, q + 1, y);
  }
  uint64_t u_ = u - 1;
  return divmod(x_, y, q, u_);
}

uint64_t Nat::div(uint64_t eta0_, uint64_t eta1_) {
  return eta1_ != 0 ? eta0_ / eta1_ : 0;
}

uint64_t Nat::modulo(uint64_t eta0_, uint64_t eta1_) {
  return eta1_ != 0 ? eta0_ % eta1_ : eta0_;
}

uint64_t Nat::gcd(uint64_t a, uint64_t b) {
  if (a == 0) {
    return b;
  }
  uint64_t a_ = a - 1;
  uint64_t S1 = a_ + 1;
  return gcd(S1 != 0 ? b % S1 : b, a_ + 1);
}

uint64_t Nat::square(uint64_t n) { return n * n; }

uint64_t Nat::sqrt_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r) {
  if (k == 0) {
    return p;
  }
  uint64_t k_ = k - 1;
  if (r == 0) {
    return sqrt_iter(k_, p + 1, q + 1 + 1, q + 1 + 1);
  }
  uint64_t r_ = r - 1;
  return sqrt_iter(k_, p, q, r_);
}

uint64_t Nat::sqrt(uint64_t n) { return sqrt_iter(n, 0, 0, 0); }

uint64_t Nat::log2_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r) {
  if (k == 0) {
    return p;
  }
  uint64_t k_ = k - 1;
  if (r == 0) {
    return log2_iter(k_, p + 1, q + 1, q);
  }
  uint64_t r_ = r - 1;
  return log2_iter(k_, p, q + 1, r_);
}

uint64_t Nat::log2(uint64_t n) {
  return log2_iter(crane::saturating_sub(n, UINT64_C(1)), 0, 1, 0);
}

uint64_t Nat::div2(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    return 0;
  }
  uint64_t n_ = n0 - 1;
  return div2(n_) + 1;
}

bool Nat::testbit(uint64_t a, uint64_t n) {
  if (n == 0) {
    return odd(a);
  }
  uint64_t n0 = n - 1;
  return testbit(div2(a), n0);
}

uint64_t Nat::shiftl(uint64_t a, uint64_t n) {
  if (n == 0) {
    return a;
  }
  uint64_t n0 = n - 1;
  auto shiftl1 = shiftl(a, n0);
  return shiftl1 + shiftl1;
}

uint64_t Nat::shiftr(uint64_t a, uint64_t n) {
  if (n == 0) {
    return a;
  }
  uint64_t n0 = n - 1;
  return div2(shiftr(a, n0));
}

uint64_t Nat::land(uint64_t a, uint64_t b) {
  return bitwise(
      [](bool _x0, bool _x1) -> bool { return _x0 && _x1; },
      a,
      a,
      b);
}

uint64_t Nat::lor(uint64_t a, uint64_t b) {
  return bitwise(
      [](bool _x0, bool _x1) -> bool { return _x0 || _x1; },
      std::max(a, b),
      a,
      b);
}

uint64_t Nat::ldiff(uint64_t a, uint64_t b) {
  return bitwise([](bool b0, bool b_) { return b0 && !b_; }, a, a, b);
}

uint64_t Nat::lxor(uint64_t a, uint64_t b) {
  return bitwise(Datatypes::xorb, std::max(a, b), a, b);
}

Decidable Nat::Decidable_eq_nat(uint64_t x, uint64_t y) {
  return Decidable{x == y};
}

Decidable Nat::Decidable_le_nat(uint64_t x, uint64_t y) {
  return Decidable{x <= y};
}

bool Nat::eq_dec(uint64_t eta0_, uint64_t eta1_) { return eta0_ == eta1_; }

Reflect Nat::leb_spec0(uint64_t x, uint64_t y) {
  return Bool::iff_reflect(x <= y);
}

Reflect Nat::ltb_spec0(uint64_t x, uint64_t y) {
  return Bool::iff_reflect(x < y);
}

bool Nat::Private_Dec::max_dec(uint64_t n, uint64_t m) {
  return max_case<bool>(
      n,
      m,
      [](uint64_t, uint64_t, bool h0) -> bool { return h0; },
      true,
      false);
}

bool Nat::Private_Dec::min_dec(uint64_t n, uint64_t m) {
  return min_case<bool>(
      n,
      m,
      [](uint64_t, uint64_t, bool h0) -> bool { return h0; },
      true,
      false);
}

bool Nat::max_dec(uint64_t n, uint64_t m) { return Private_Dec::max_dec(n, m); }

bool Nat::min_dec(uint64_t n, uint64_t m) { return Private_Dec::min_dec(n, m); }

uint64_t Nat::sqrt_up(uint64_t a) {
  switch ((0 < a ? Comparison::LT
                 : (a < 0 ? Comparison::GT : Comparison::EQ))) {
  case Comparison::LT: {
    return sqrt(crane::saturating_sub(a, UINT64_C(1))) + 1;
  }
  default: {
    return 0;
  }
  }
}

uint64_t Nat::log2_up(uint64_t a) {
  switch ((1 < a ? Comparison::LT
                 : (a < 1 ? Comparison::GT : Comparison::EQ))) {
  case Comparison::LT: {
    return log2(crane::saturating_sub(a, UINT64_C(1))) + 1;
  }
  default: {
    return 0;
  }
  }
}

uint64_t Nat::Private_NLcmProp::lcm(uint64_t a, uint64_t b) {
  auto gcd1 = gcd(a, b);
  return a * (gcd1 != 0 ? b / gcd1 : 0);
}

uint64_t Nat::lcm(uint64_t a, uint64_t b) {
  auto gcd1 = gcd(a, b);
  return a * (gcd1 != 0 ? b / gcd1 : 0);
}

Reflect Nat::eqb_spec(uint64_t x, uint64_t y) {
  return Bool::iff_reflect(x == y);
}

uint64_t Nat::b2n(bool b) {
  if (b) {
    return 1;
  }
  return 0;
}

uint64_t Nat::setbit(uint64_t a, uint64_t n) { return lor(a, shiftl(1, n)); }

uint64_t Nat::clearbit(uint64_t a, uint64_t n) {
  return ldiff(a, shiftl(1, n));
}

uint64_t Nat::ones(uint64_t n) {
  return crane::saturating_sub(shiftl(1, n), UINT64_C(1));
}

uint64_t Nat::lnot(uint64_t a, uint64_t n) { return lxor(a, ones(n)); }

bool Nat::Even_Odd_dec(uint64_t n) {
  if (n == 0) {
    return true;
  }
  uint64_t n0 = n - 1;
  return !Even_Odd_dec(n0);
}

Nat::EvenT Nat::EvenT_2(uint64_t, uint64_t h0) {
  // Precondition: n == (2 * m)
  const uint64_t &x = h0;
  return x + 1;
}

Nat::OddT Nat::OddT_2(uint64_t, uint64_t h0) {
  // Precondition: n == (2 * m + 1)
  const uint64_t &x = h0;
  return x + 1;
}

Nat::OddT Nat::EvenT_S_OddT(uint64_t, uint64_t h) {
  // Precondition: (S n) == (2 * m)
  const uint64_t &x = h;
  if (x == 0) {
    throw std::logic_error("absurd case");
  }
  uint64_t n = x - 1;
  return n;
}

Nat::EvenT Nat::OddT_S_EvenT(uint64_t, uint64_t h) {
  // Precondition: (S n) == (2 * m + 1)
  const uint64_t &x = h;
  return x;
}

Nat::EvenT Nat::even_EvenT(uint64_t n) {
  if (n == 0) {
    return EvenT_0;
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    throw std::logic_error("absurd case");
  }
  uint64_t n1 = n0 - 1;
  uint64_t he = even_EvenT(n1);
  return EvenT_2(n1, he);
}

Nat::OddT Nat::odd_OddT(uint64_t n) {
  if (n == 0) {
    throw std::logic_error("absurd case");
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    return OddT_1;
  }
  uint64_t n1 = n0 - 1;
  uint64_t he = odd_OddT(n1);
  return OddT_2(n1, he);
}

Nat::EvenT Nat::Even_EvenT(uint64_t x) { return even_EvenT(x); }

Nat::OddT Nat::Odd_OddT(uint64_t x) { return odd_OddT(x); }

Sum<Nat::EvenT, Nat::OddT> Nat::EvenT_OddT_dec(uint64_t n) {
  return even(n) ? Sum<Nat::EvenT, Nat::OddT>::inl(even_EvenT(n))
                 : Sum<Nat::EvenT, Nat::OddT>::inr(odd_OddT(n));
}

bool NatModuleMissingMembers::test_set(uint64_t n) {
  return FunSet::mem(n, FunSet::add(n, FunSet::empty()));
}

bool Datatypes::xorb(bool b1, bool b2) {
  if (b1) {
    return !b2;
  }
  return b2;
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
