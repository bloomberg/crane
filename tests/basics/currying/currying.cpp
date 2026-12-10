#include "currying.h"

uint64_t Currying::add3(uint64_t a, uint64_t b, uint64_t c) {
  return a + (b + c);
}

uint64_t Currying::add3_partial1(uint64_t b, uint64_t c) {
  return add3(1, b, c);
}

uint64_t Currying::add3_partial2(uint64_t c) { return add3(1, 2, c); }

uint64_t Currying::pair_add(const Currying::pair<uint64_t, uint64_t> &p) {
  const auto &[a, b] = p;
  return a + b;
}

uint64_t Currying::curried_add(uint64_t x, uint64_t x0) {
  return curry<uint64_t, uint64_t, uint64_t>(pair_add, x, x0);
}

uint64_t Currying::uncurried_add3(
    const Currying::pair<uint64_t, Currying::pair<uint64_t, uint64_t>> &p) {
  const auto &[a, bc] = p;
  const auto &[b, c] = bc;
  return add3(a, b, c);
}

uint64_t Currying::sub(uint64_t n, uint64_t m) {
  return crane::saturating_sub(n, m);
}

uint64_t Currying::flipped_sub(uint64_t x, uint64_t x0) {
  return flip<uint64_t, uint64_t, uint64_t>(sub, x, x0);
}

uint64_t Currying::add_base(uint64_t n, uint64_t m) { return n + m; }

uint64_t Currying::add_ten(uint64_t n) { return add_base(10, n); }
