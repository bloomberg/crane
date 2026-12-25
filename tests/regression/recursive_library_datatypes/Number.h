#pragma once
/// @file
/// ## Decimal or Hexadecimal numbers

#include <utility>
#include <variant>

#include "Decimal.h"
#include "Hexadecimal.h"

namespace Number {
struct NumberNotations {};

struct Uint {
  // TYPES
  struct UIntDecimal {
    Decimal::Uint u;
  };

  struct UIntHexadecimal {
    Hexadecimal::Uint u;
  };

  using variant_t = std::variant<UIntDecimal, UIntHexadecimal>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Uint() {}

  explicit Uint(UIntDecimal _v) : v_(std::move(_v)) {}

  explicit Uint(UIntHexadecimal _v) : v_(std::move(_v)) {}

  static Uint uintdecimal(Decimal::Uint u) {
    return Uint(UIntDecimal{std::move(u)});
  }

  static Uint uinthexadecimal(Hexadecimal::Uint u) {
    return Uint(UIntHexadecimal{std::move(u)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool uint_beq(const Uint &y) const;
  bool uint_eq_dec(const Uint &y) const;

  /// Pseudo-conversion functions used when declaring Number Notations on `uint`
  /// and `int`.
  Uint uint_of_uint() const { return *this; }
};

struct Signed_int {
  // TYPES
  struct IntDecimal {
    Decimal::Signed_int i;
  };

  struct IntHexadecimal {
    Hexadecimal::Signed_int i;
  };

  using variant_t = std::variant<IntDecimal, IntHexadecimal>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Signed_int() {}

  explicit Signed_int(IntDecimal _v) : v_(std::move(_v)) {}

  explicit Signed_int(IntHexadecimal _v) : v_(std::move(_v)) {}

  static Signed_int intdecimal(Decimal::Signed_int i) {
    return Signed_int(IntDecimal{std::move(i)});
  }

  static Signed_int inthexadecimal(Hexadecimal::Signed_int i) {
    return Signed_int(IntHexadecimal{std::move(i)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool signed_int_beq(const Signed_int &y) const;
  bool signed_int_eq_dec(const Signed_int &y) const;

  Signed_int int_of_int() const { return *this; }
};

struct Number {
  // TYPES
  struct Decimal {
    ::Decimal::Decimal d;
  };

  struct Hexadecimal {
    ::Hexadecimal::Hexadecimal h;
  };

  using variant_t = std::variant<Decimal, Hexadecimal>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Number() {}

  explicit Number(Decimal _v) : v_(std::move(_v)) {}

  explicit Number(Hexadecimal _v) : v_(std::move(_v)) {}

  static Number decimal(::Decimal::Decimal d) {
    return Number(Decimal{std::move(d)});
  }

  static Number hexadecimal(::Hexadecimal::Hexadecimal h) {
    return Number(Hexadecimal{std::move(h)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool number_beq(const Number &y) const;
  bool number_eq_dec(const Number &y) const;
};
} // namespace Number
