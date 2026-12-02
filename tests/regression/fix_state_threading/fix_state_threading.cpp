#include "fix_state_threading.h"

std::pair<List<uint64_t>, uint64_t>
FixStateThreading::reverse_count(const List<uint64_t> &l,
                                 const List<uint64_t> &acc) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return std::make_pair(acc, UINT64_C(0));
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    auto [acc_, n] = reverse_count(*rest, List<uint64_t>::cons(x, acc));
    return std::make_pair(std::move(acc_), n + 1);
  }
}

std::pair<List<uint64_t>, List<uint64_t>>
FixStateThreading::collect_odds_evens(const List<uint64_t> &l,
                                      const List<uint64_t> &odds,
                                      const List<uint64_t> &evens) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return std::make_pair(odds, evens);
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    return Nat::even(x)
        ? collect_odds_evens(*rest, odds, List<uint64_t>::cons(x, evens))
        : collect_odds_evens(*rest, List<uint64_t>::cons(x, odds), evens);
  }
}

std::pair<uint64_t, uint64_t>
FixStateThreading::sum_with_acc(const List<uint64_t> &l, uint64_t acc) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return std::make_pair(acc, UINT64_C(0));
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    auto [acc_, s] = sum_with_acc(*rest, acc + x);
    return std::make_pair(acc_, s + 1);
  }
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
