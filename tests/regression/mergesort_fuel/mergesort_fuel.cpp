#include "mergesort_fuel.h"

std::pair<List<uint64_t>, List<uint64_t>>
MergesortFuel::split(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
  } else {
    const auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v());
    auto &&_sv0 = *l0;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return std::make_pair(List<uint64_t>::cons(x, List<uint64_t>::nil()),
                            List<uint64_t>::nil());
    } else {
      const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
      auto [l1, l2] = split(*rest);
      return std::make_pair(List<uint64_t>::cons(x, std::move(l1)),
                            List<uint64_t>::cons(y, std::move(l2)));
    }
  }
}

List<uint64_t> MergesortFuel::merge(List<uint64_t> l1,
                                    const List<uint64_t> &l2) {
  auto merge_aux_impl =
      [&](auto &_self_merge_aux, const List<uint64_t> &l3) -> List<uint64_t> {
        if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
          return l3;
        } else {
          const auto &[a1, l1_] = std::get<List<uint64_t>::Cons>(l1.v());
          if (std::holds_alternative<List<uint64_t>::Nil>(l3.v())) {
            return l1;
          } else {
            const auto &[a2, l2_] = std::get<List<uint64_t>::Cons>(l3.v());
            return Compare_dec::le_lt_dec(a1, a2)
                ? List<uint64_t>::cons(a1, merge(*l1_, l3))
                : List<uint64_t>::cons(a2,
                                       _self_merge_aux(_self_merge_aux, *l2_));
          }
        }
      };
  return merge_aux_impl(merge_aux_impl, l2);
}

List<uint64_t> MergesortFuel::msort_go(uint64_t fuel, const List<uint64_t> &l) {
  if (fuel == 0) {
    return l;
  }
  uint64_t fuel_ = fuel - 1;
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v());
    auto &&_sv = *l0;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return List<uint64_t>::cons(x, List<uint64_t>::nil());
    } else {
      auto [l1, l2] = split(l);
      return merge(msort_go(fuel_, l1), msort_go(fuel_, l2));
    }
  }
}

List<uint64_t> MergesortFuel::msort(const List<uint64_t> &l) {
  return msort_go(l.length(), l);
}

bool Compare_dec::le_lt_dec(uint64_t n, uint64_t m) {
  if (n == 0) {
    return true;
  }
  uint64_t n0 = n - 1;
  if (m == 0) {
    return false;
  }
  uint64_t n1 = m - 1;
  if (le_lt_dec(n0, n1)) {
    return true;
  }
  return false;
}
