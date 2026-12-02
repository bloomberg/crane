#include "type_family_constant_motive.h"

bool Nat::Private_Dec::max_dec(uint64_t n, uint64_t m) {
  return max_case<bool>(
      n,
      m,
      [](uint64_t, uint64_t, bool h0) -> bool {
        if (h0) {
          return true;
        }
        return false;
      },
      true,
      false);
}

bool Nat::max_dec(uint64_t n, uint64_t m) { return Private_Dec::max_dec(n, m); }

bool TypeFamilyConstantMotive::larger_is_first(uint64_t n, uint64_t m) {
  return pick<bool>(
      n,
      m,
      [](uint64_t, uint64_t, bool b) { return b; },
      true,
      false);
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
