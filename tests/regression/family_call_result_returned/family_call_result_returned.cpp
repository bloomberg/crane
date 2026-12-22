#include "family_call_result_returned.h"

FamilyCallResultReturned::den
FamilyCallResultReturned::get(FamilyCallResultReturned::Ty t, uint64_t n) {
  switch (t) {
  case Ty::TN: {
    return n;
  }
  case Ty::TB: {
    return Nat::even(n);
  }
  default:
    std::unreachable();
  }
}

uint64_t FamilyCallResultReturned::f(uint64_t n) {
  return crane::any_cast<uint64_t>(get(Ty::TN, n));
}

bool FamilyCallResultReturned::b(uint64_t n) {
  return crane::any_cast<bool>(get(Ty::TB, n));
}

uint64_t FamilyCallResultReturned::squared(uint64_t n) {
  uint64_t x = crane::any_cast<uint64_t>(get(Ty::TN, n));
  return x * x;
}

List<uint64_t> FamilyCallResultReturned::listed(uint64_t n) {
  return List<uint64_t>::cons(crane::any_cast<uint64_t>(get(Ty::TN, n)),
                              List<uint64_t>::cons(n, List<uint64_t>::nil()));
}

FamilyCallResultReturned::car
FamilyCallResultReturned::point_of(const FamilyCallResultReturned::pointed &m) {
  return m.point;
}

uint64_t FamilyCallResultReturned::carried(uint64_t) {
  return crane::any_cast<uint64_t>(point_of(nat_pointed));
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
