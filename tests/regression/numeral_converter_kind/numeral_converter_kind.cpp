#include "numeral_converter_kind.h"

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

std::optional<uint64_t> Nat::of_int(const Signed_int &d) {
  auto &&_sv = d.norm();
  if (std::holds_alternative<Signed_int::Pos>(_sv.v())) {
    const auto &[u] = std::get<Signed_int::Pos>(_sv.v());
    return std::make_optional<uint64_t>(of_uint(u));
  } else {
    return std::optional<uint64_t>();
  }
}

std::optional<uint64_t> Nat::of_hex_int(const Signed_int0 &d) {
  auto &&_sv = d.norm0();
  if (std::holds_alternative<Signed_int0::Pos0>(_sv.v())) {
    const auto &[u] = std::get<Signed_int0::Pos0>(_sv.v());
    return std::make_optional<uint64_t>(of_hex_uint(u));
  } else {
    return std::optional<uint64_t>();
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
