#include "pair_abstract_components_by_reference.h"

Comparison PairAbstractComponentsByReference::NatListCmp::compare(
    const List<uint64_t> &x, const List<uint64_t> &y) {
  if (std::holds_alternative<List<uint64_t>::Nil>(x.v())) {
    if (std::holds_alternative<List<uint64_t>::Nil>(y.v())) {
      return Comparison::EQ;
    } else {
      return Comparison::LT;
    }
  } else {
    const auto &[a, x_] = std::get<List<uint64_t>::Cons>(x.v());
    if (std::holds_alternative<List<uint64_t>::Nil>(y.v())) {
      return Comparison::GT;
    } else {
      const auto &[b, y_] = std::get<List<uint64_t>::Cons>(y.v());
      switch (
          (a < b ? Comparison::LT
                 : (b < a ? Comparison::GT : Comparison::EQ))) {
      case Comparison::EQ: {
        return compare(*x_, *y_);
      }
      case Comparison::LT: {
        return Comparison::LT;
      }
      case Comparison::GT: {
        return Comparison::GT;
      }
      default:
        std::unreachable();
      }
    }
  }
}

Comparison PairAbstractComponentsByReference::NatCmp::compare(uint64_t n,
                                                              uint64_t m) {
  return n < m ? Comparison::LT : (m < n ? Comparison::GT : Comparison::EQ);
}

uint64_t
PairAbstractComponentsByReference::sum_pair(std::pair<uint64_t, uint64_t> p) {
  const auto &[a, b] = p;
  return a + b;
}
