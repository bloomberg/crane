#include "empty_inductive_decimal_uint.h"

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

String NilEmpty::string_of_uint(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return String::emptystring();
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::FALSE_, Bool_::FALSE_, Bool_::FALSE_,
                      Bool_::FALSE_, Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_,
                      Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_, Bool_::FALSE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::FALSE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::FALSE_, Bool_::FALSE_, Bool_::TRUE_, Bool_::FALSE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::TRUE_, Bool_::FALSE_, Bool_::TRUE_, Bool_::FALSE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::FALSE_, Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::TRUE_, Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::FALSE_, Bool_::FALSE_, Bool_::FALSE_, Bool_::TRUE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  } else {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return String::string0(
        Ascii::ascii0(Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_, Bool_::TRUE_,
                      Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_, Bool_::FALSE_),
        string_of_uint(*d0));
  }
}

String NilZero::string_of_uint(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return String::string0(
        Ascii::ascii0(Bool_::FALSE_, Bool_::FALSE_, Bool_::FALSE_,
                      Bool_::FALSE_, Bool_::TRUE_, Bool_::TRUE_, Bool_::FALSE_,
                      Bool_::FALSE_),
        String::emptystring());
  } else {
    return NilEmpty::string_of_uint(d);
  }
}

String EmptyInductiveDecimalUint::s(const Nat::nat &n) {
  return NilZero::string_of_uint(Nat::to_uint(n));
}

Uint Nat::to_little_uint(const Nat::nat &n, Uint acc) {
  if (std::holds_alternative<Nat::nat::O>(n.v())) {
    return acc;
  } else {
    const auto &[n0] = std::get<Nat::nat::S>(n.v());
    return to_little_uint(*n0, Little::succ(acc));
  }
}

Uint Nat::to_uint(const Nat::nat &n) {
  return to_little_uint(n, Uint::d0(Uint::nil())).rev();
}
