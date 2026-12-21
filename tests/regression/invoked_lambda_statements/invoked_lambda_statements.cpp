#include "invoked_lambda_statements.h"

uint64_t InvokedLambdaStatements::two_heads(const List<uint64_t> &l1,
                                            const List<uint64_t> &l2) {
  uint64_t h;
  if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
    h = 7;
  } else {
    const auto &[h0, _] = std::get<List<uint64_t>::Cons>(l1.v());
    h = h0;
  }
  uint64_t t;
  if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
    t = h;
  } else {
    const auto &[h0, t0] = std::get<List<uint64_t>::Cons>(l2.v());
    t = h0 + t0->length();
  }
  return h * 100 + t;
}

uint64_t
InvokedLambdaStatements::shadowed_pairs(uint64_t a, uint64_t b,
                                        std::pair<uint64_t, uint64_t> p,
                                        std::pair<uint64_t, uint64_t> q) {
  uint64_t x;
  const auto &[a0, b0] = p;
  x = a0 * b0;
  uint64_t y;
  const auto &[a1, b1] = q;
  y = a1 + b1 + x;
  return a * 1000 + b * 100 + x * 10 + y;
}

uint64_t InvokedLambdaStatements::nested_lets(bool b, const List<uint64_t> &l) {
  uint64_t r;
  if (b) {
    uint64_t r0;
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      r0 = 1;
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
      uint64_t y = x + 1;
      r0 = y * y;
    }
    r = r0 + r0;
  } else {
    r = 0;
  }
  return r + l.length();
}

uint64_t InvokedLambdaStatements::counted(const List<uint64_t> &l) {
  auto go_impl = [](auto &_self_go, const List<uint64_t> &l0) -> uint64_t {
    if (std::holds_alternative<List<uint64_t>::Nil>(l0.v())) {
      return 0;
    }
    const auto &[x, r] = std::get<List<uint64_t>::Cons>(l0.v());
    return x + _self_go(_self_go, *r);
  };
  auto go = [&](const List<uint64_t> &l0) -> uint64_t {
    return go_impl(go_impl, l0);
  };
  return go(l) + UINT64_C(1);
}

uint64_t InvokedLambdaStatements::kept(uint64_t n, const List<uint64_t> &l,
                                       crane::fn<uint64_t(uint64_t)> acc) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return acc(n);
  }
  const auto &[x, r] = std::get<List<uint64_t>::Cons>(l.v());
  return kept(n, *r, [&]() -> crane::fn<uint64_t(uint64_t)> {
    if (x == 0) {
      return acc;
    }
    uint64_t k = x - 1;
    return [=, acc = std::move(acc)](uint64_t y) { return acc(y) + k; };
  }());
}

uint64_t InvokedLambdaStatements::said(bool b, const List<uint64_t> &l) {
  {
    if (b) {
      std::cout << "yes" << '\n';
    }
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    std::cout << "none" << '\n';
    return 0;
  }
  const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
  return x;
}
