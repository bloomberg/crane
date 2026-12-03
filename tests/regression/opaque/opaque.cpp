#include "opaque.h"

uint64_t Opaque::safe_pred(uint64_t n) {
  if (n == 0) {
    throw std::logic_error("absurd case");
  }
  return n - 1;
}

uint64_t Opaque::pred_of_succ(uint64_t n) { return safe_pred(n + 1); }

bool Opaque::nat_eq_dec(uint64_t n, uint64_t x) {
  if (n == 0) {
    return x == 0;
  }
  uint64_t n0 = n - 1;
  if (x == 0) {
    return false;
  }
  uint64_t n1 = x - 1;
  return nat_eq_dec(n0, n1);
}

bool Opaque::are_equal(uint64_t n, uint64_t m) { return nat_eq_dec(n, m); }

uint64_t Opaque::bounded_add(uint64_t, uint64_t, uint64_t) {
  throw std::logic_error(
      "unrealized axiom: CraneTestsRegression.opaque.Opaque.Opaque.bounded_add");
}
