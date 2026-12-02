#include "cps.h"

uint64_t CPS::fact_cps(uint64_t n, const crane::fn<uint64_t(uint64_t)> &k) {
  if (n == 0) {
    return k(UINT64_C(1));
  }
  uint64_t n_ = n - 1;
  return fact_cps(n_, [=, k = k](uint64_t r) { return k((n_ + 1) * r); });
}

uint64_t CPS::factorial(uint64_t n) {
  return fact_cps(n, [](uint64_t x) { return x; });
}

uint64_t CPS::fib_cps(uint64_t n, const crane::fn<uint64_t(uint64_t)> &k) {
  if (n == 0) {
    return k(UINT64_C(0));
  }
  uint64_t n1 = n - 1;
  if (n1 == 0) {
    return k(UINT64_C(1));
  }
  uint64_t n_ = n1 - 1;
  return fib_cps(n_, [=, k = k](uint64_t a) {
    return fib_cps(n1, [=, k = k](uint64_t b) { return k(a + b); });
  });
}

uint64_t CPS::fibonacci(uint64_t n) {
  return fib_cps(n, [](uint64_t x) { return x; });
}

uint64_t CPS::tree_sum_cps(const CPS::tree &t,
                           const crane::fn<uint64_t(uint64_t)> &k) {
  if (std::holds_alternative<CPS::tree::Leaf>(t.v())) {
    const auto &[n] = std::get<CPS::tree::Leaf>(t.v());
    return k(n);
  } else {
    const auto &[l, r] = std::get<CPS::tree::Node>(t.v());
    const CPS::tree &l_value = *l;
    const CPS::tree &r_value = *r;
    return tree_sum_cps(l_value, [=, k = k, r_value = r_value](uint64_t sl) {
      return tree_sum_cps(r_value,
                          [=, k = k](uint64_t sr) { return k(sl + sr); });
    });
  }
}

uint64_t CPS::tree_sum(const CPS::tree &t) {
  return tree_sum_cps(t, [](uint64_t x) { return x; });
}

uint64_t CPS::sum_cps(const List<uint64_t> &l,
                      const crane::fn<uint64_t(uint64_t)> &k) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return k(UINT64_C(0));
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    const List<uint64_t> &rest_value = *rest;
    return sum_cps(rest_value, [=, k = k](uint64_t r) { return k(x + r); });
  }
}

uint64_t CPS::list_sum(const List<uint64_t> &l) {
  return sum_cps(l, [](uint64_t x) { return x; });
}

uint64_t
CPS::partition_cps(crane::fn<bool(uint64_t)> p, const List<uint64_t> &l,
                   crane::fn<uint64_t(List<uint64_t>, List<uint64_t>)> k) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return k(List<uint64_t>::nil(), List<uint64_t>::nil());
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    const List<uint64_t> &rest_value = *rest;
    return partition_cps(
        p, rest_value, [=, k = std::move(k)](const List<uint64_t> &yes,
                                             const List<uint64_t> &no)
            -> uint64_t {
              return p(x) ? k(List<uint64_t>::cons(x, yes), no)
                          : k(yes, List<uint64_t>::cons(x, no));
            });
  }
}

uint64_t CPS::count_evens(const List<uint64_t> &l) {
  return partition_cps(
      Nat::even, l,
      [](const List<uint64_t> &yes, List<uint64_t>) { return yes.length(); });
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
