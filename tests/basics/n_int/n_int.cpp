#include "n_int.h"

unsigned int Pos::add_carry(unsigned int x, unsigned int y) {
  if (x == 1u) {
    if (y == 1u) {
      return 3;
    }
    if (y % 2u != 0u) {
      unsigned int q = (y - 1u) / 2u;
      return 2u * (q + 1u) + 1u;
    } else {
      unsigned int q = y / 2u;
      return 2u * (q + 1u);
    }
  }
  if (x % 2u != 0u) {
    unsigned int p = (x - 1u) / 2u;
    if (y == 1u) {
      return 2u * (p + 1u) + 1u;
    }
    if (y % 2u != 0u) {
      unsigned int q = (y - 1u) / 2u;
      return 2u * add_carry(p, q) + 1u;
    } else {
      unsigned int q = y / 2u;
      return 2u * add_carry(p, q);
    }
  } else {
    unsigned int p = x / 2u;
    if (y == 1u) {
      return 2u * (p + 1u);
    }
    if (y % 2u != 0u) {
      unsigned int q = (y - 1u) / 2u;
      return 2u * add_carry(p, q);
    } else {
      unsigned int q = y / 2u;
      return 2u * (p + q) + 1u;
    }
  }
}

unsigned int NIntTest::add_test(unsigned int n, unsigned int m) {
  return n + m;
}

unsigned int NIntTest::mul_test(unsigned int n, unsigned int m) {
  return n * m;
}

unsigned int NIntTest::sub_test(unsigned int n, unsigned int m) {
  return std::sub_sat(n, m);
}

unsigned int NIntTest::div_test(unsigned int a, unsigned int b) {
  return b == 0u ? 0u : a / b;
}

bool NIntTest::eqb_test(unsigned int n, unsigned int m) { return n == m; }

bool NIntTest::ltb_test(unsigned int x, unsigned int y) { return x < y; }

bool NIntTest::leb_test(unsigned int x, unsigned int y) { return x <= y; }

unsigned int NIntTest::succ_test(unsigned int n) { return n + 1u; }

unsigned int NIntTest::pred_test(unsigned int n) { return std::sub_sat(n, 1u); }

unsigned int NIntTest::double_test(unsigned int n) { return n * 2u; }

bool NIntTest::is_zero(unsigned int n) {
  if (n == 0u) {
    return true;
  }
  return false;
}

unsigned int NIntTest::pos_add(unsigned int x, unsigned int y) { return x + y; }

unsigned int NIntTest::pos_succ(unsigned int x) { return x + 1u; }
