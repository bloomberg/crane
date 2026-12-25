#include "Number.h"

#include "Decimal.h"
#include "Hexadecimal.h"

namespace Number {
bool Uint::uint_beq(const Uint &y) const {
  if (std::holds_alternative<Uint::UIntDecimal>(this->v())) {
    const auto &[u] = std::get<Uint::UIntDecimal>(this->v());
    if (std::holds_alternative<Uint::UIntHexadecimal>(y.v())) {
      return false;
    } else {
      const auto &[u0] = std::get<Uint::UIntDecimal>(y.v());
      return u.uint_beq(u0);
    }
  } else {
    const auto &[u] = std::get<Uint::UIntHexadecimal>(this->v());
    if (std::holds_alternative<Uint::UIntDecimal>(y.v())) {
      return false;
    } else {
      const auto &[u0] = std::get<Uint::UIntHexadecimal>(y.v());
      return u.uint_beq(u0);
    }
  }
}

bool Uint::uint_eq_dec(const Uint &y) const {
  bool h;
  bool b = this->uint_beq(y);
  if (b) {
    h = true;
  } else {
    h = false;
  }
  return h;
}

bool Signed_int::signed_int_beq(const Signed_int &y) const {
  if (std::holds_alternative<Signed_int::IntDecimal>(this->v())) {
    const auto &[i] = std::get<Signed_int::IntDecimal>(this->v());
    if (std::holds_alternative<Signed_int::IntHexadecimal>(y.v())) {
      return false;
    } else {
      const auto &[i0] = std::get<Signed_int::IntDecimal>(y.v());
      return i.signed_int_beq(i0);
    }
  } else {
    const auto &[i] = std::get<Signed_int::IntHexadecimal>(this->v());
    if (std::holds_alternative<Signed_int::IntDecimal>(y.v())) {
      return false;
    } else {
      const auto &[i0] = std::get<Signed_int::IntHexadecimal>(y.v());
      return i.signed_int_beq(i0);
    }
  }
}

bool Signed_int::signed_int_eq_dec(const Signed_int &y) const {
  bool h;
  bool b = this->signed_int_beq(y);
  if (b) {
    h = true;
  } else {
    h = false;
  }
  return h;
}

bool Number::number_beq(const Number &y) const {
  if (std::holds_alternative<Number::Decimal>(this->v())) {
    const auto &[d] = std::get<Number::Decimal>(this->v());
    if (std::holds_alternative<Number::Hexadecimal>(y.v())) {
      return false;
    } else {
      const auto &[d0] = std::get<Number::Decimal>(y.v());
      return d.decimal_beq(d0);
    }
  } else {
    const auto &[h] = std::get<Number::Hexadecimal>(this->v());
    if (std::holds_alternative<Number::Decimal>(y.v())) {
      return false;
    } else {
      const auto &[h0] = std::get<Number::Hexadecimal>(y.v());
      return h.hexadecimal_beq(h0);
    }
  }
}

bool Number::number_eq_dec(const Number &y) const {
  bool h;
  bool b = this->number_beq(y);
  if (b) {
    h = true;
  } else {
    h = false;
  }
  return h;
}
} // namespace Number
