#include "mutual_recursion.h"

bool MutualRecursion::even(uint64_t n) {
  if (n == 0) {
    return true;
  }
  uint64_t n_ = n - 1;
  return odd(n_);
}

bool MutualRecursion::odd(uint64_t n) {
  if (n == 0) {
    return false;
  }
  uint64_t n_ = n - 1;
  return even(n_);
}

uint64_t MutualRecursion::sum_even_indices(uint64_t n, uint64_t acc) {
  if (n == 0) {
    return acc;
  }
  uint64_t n_ = n - 1;
  return sum_odd_indices(n_, acc);
}

uint64_t MutualRecursion::sum_odd_indices(uint64_t n, uint64_t acc) {
  if (n == 0) {
    return acc;
  }
  uint64_t n_ = n - 1;
  return sum_even_indices(n_, acc + n);
}

uint64_t MutualRecursion::process_a(uint64_t n, uint64_t m) {
  if (n == 0) {
    return m;
  }
  uint64_t n_ = n - 1;
  return process_b(n_, m) + n;
}

uint64_t MutualRecursion::process_b(uint64_t n, uint64_t m) {
  if (n == 0) {
    return m;
  }
  uint64_t n_ = n - 1;
  return process_a(n_, m) + m;
}

uint64_t MutualRecursion::eval_expr(const MutualRecursion::expr &e) {
  if (std::holds_alternative<MutualRecursion::expr::Val>(e.v())) {
    const auto &[n] = std::get<MutualRecursion::expr::Val>(e.v());
    return n;
  } else if (std::holds_alternative<MutualRecursion::expr::BinOp>(e.v())) {
    const auto &[op, l, r] = std::get<MutualRecursion::expr::BinOp>(e.v());
    if (op == 0) {
      return eval_expr(*l) + eval_expr(*r);
    }
    return eval_expr(*l) * eval_expr(*r);
  } else {
    const auto &[op, e_] = std::get<MutualRecursion::expr::UnOp>(e.v());
    if (op == 0) {
      return eval_expr(*e_);
    }
    return 0;
  }
}

uint64_t MutualRecursion::f1(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  return 1 + f2(n_);
}

uint64_t MutualRecursion::f2(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  return 2 + f3(n_);
}

uint64_t MutualRecursion::f3(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  return 3 + f1(n_);
}
