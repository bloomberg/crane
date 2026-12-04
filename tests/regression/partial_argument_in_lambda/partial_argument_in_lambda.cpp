#include "partial_argument_in_lambda.h"

PartialArgumentInLambda::consumer
PartialArgumentInLambda::prefixed(PartialArgumentInLambda::consumer k,
                                  List<uint64_t> l1) {
  return [=, k = std::move(k), l1 = std::move(l1)](List<uint64_t> l2,
                                                   uint64_t x) {
    return k(l1.app(std::move(l2)), x);
  };
}

uint64_t PartialArgumentInLambda::sum_with(const List<uint64_t> &l,
                                           uint64_t n) {
  return l.template fold_left<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      n);
}

uint64_t PartialArgumentInLambda::sum3(uint64_t a, uint64_t b, uint64_t c) {
  return a + b + c;
}

PartialArgumentInLambda::c3
PartialArgumentInLambda::one_binder(PartialArgumentInLambda::c3 k) {
  return [=, k = std::move(k)](uint64_t a, uint64_t x, uint64_t x0) {
    return k(a + 1, x, x0);
  };
}

PartialArgumentInLambda::c3
PartialArgumentInLambda::two_binders(PartialArgumentInLambda::c3 k) {
  return [=, k = std::move(k)](uint64_t a, uint64_t b, uint64_t x) {
    return k(a + b, b, x);
  };
}

uint64_t PartialArgumentInLambda::app3(const PartialArgumentInLambda::c3 &f) {
  return f(UINT64_C(1), UINT64_C(2), UINT64_C(3));
}

PartialArgumentInLambda::consumer
PartialArgumentInLambda::under(const PartialArgumentInLambda::consumer &k,
                               const List<uint64_t> &l1) {
  crane::fn<uint64_t(uint64_t)> g =
      [=, k = k, l1 = l1](uint64_t _pa0) { return k(l1, _pa0); };
  return [=, g = std::move(g)](const List<uint64_t> &l2, uint64_t n) {
    return g(n) + l2.length();
  };
}
