#include "anon_fixpoint.h"

uint64_t AnonFixpoint::sum_to(uint64_t n) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  while (n != 0) {
    uint64_t p = n - 1;
    cur_acc = n + cur_acc;
    n = p;
  }
  return cur_acc;
}

uint64_t AnonFixpoint::factorial(uint64_t m) {
  if (m == 0) {
    return 1;
  }
  uint64_t p = m - 1;
  return m * factorial(p);
}

uint64_t AnonFixpoint::double_sum(uint64_t m) {
  if (m == 0) {
    return 0;
  }
  uint64_t p = m - 1;
  auto inner_impl = [](auto &_self_inner, uint64_t k) -> uint64_t {
    if (k == 0) {
      return 0;
    }
    uint64_t q = k - 1;
    return UINT64_C(1) + _self_inner(_self_inner, q);
  };
  auto inner = [&]() -> uint64_t { return inner_impl(inner_impl, m); };
  return inner() + double_sum(p);
}

uint64_t AnonFixpoint::gcd(uint64_t a, uint64_t b) {
  uint64_t fuel = a + b;
  // Tail recursion as a loop.
  uint64_t cur_fuel = fuel;
  while (cur_fuel != 0) {
    uint64_t f = cur_fuel - 1;
    if (b == 0) {
      return a;
    }
    uint64_t _next_y = b != 0 ? a % b : a;
    uint64_t _next_x = b;
    cur_fuel = f;
    b = _next_y;
    a = _next_x;
  }
  return a;
}

uint64_t AnonFixpoint::test_shadow(uint64_t n) {
  uint64_t foo = n + n;
  auto foo0_impl = [](auto &_self_foo0, uint64_t n0) -> uint64_t {
    if (n0 == 0) {
      return 0;
    }
    uint64_t n_ = n0 - 1;
    return _self_foo0(_self_foo0, n_) + 1;
  };
  return foo0_impl(foo0_impl, foo);
}
