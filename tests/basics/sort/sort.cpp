#include "sort.h"

List<uint64_t> Sort::sort_cons_prog(uint64_t a, const List<uint64_t> &,
                                    const List<uint64_t> &l_) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l_.v())) {
    return List<uint64_t>::cons(a, List<uint64_t>::nil());
  } else {
    const auto &[y, l] = std::get<List<uint64_t>::Cons>(l_.v());
    const List<uint64_t> &x = sort_cons_prog(a, *l, *l);
    bool s0 = a <= y;
    return s0 ? List<uint64_t>::cons(
                    a, List<uint64_t>::cons(y, crane::shared_child(l)))
              : List<uint64_t>::cons(y, x);
  }
}

List<uint64_t> Sort::isort(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[y, l0] = std::get<List<uint64_t>::Cons>(l.v());
    const List<uint64_t> &x = isort(*l0);
    return sort_cons_prog(y, *l0, x);
  }
}

List<uint64_t> Sort::merge(List<uint64_t> l1, const List<uint64_t> &l2) {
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
            return a1 <= a2
                ? List<uint64_t>::cons(a1, merge(*l1_, l3))
                : List<uint64_t>::cons(a2,
                                       _self_merge_aux(_self_merge_aux, *l2_));
          }
        }
      };
  return merge_aux_impl(merge_aux_impl, l2);
}

List<uint64_t> Sort::merge_prog(const List<uint64_t> &, List<uint64_t> l1,
                                const List<uint64_t> &l2) {
  return merge(std::move(l1), l2);
}

List<uint64_t> Sort::msort(const List<uint64_t> &ls) {
  return div_conq_split<uint64_t, List<uint64_t>>(
      List<uint64_t>::nil(),
      [](uint64_t a) { return List<uint64_t>::cons(a, List<uint64_t>::nil()); },
      [](const List<uint64_t> &ls0, const List<uint64_t> &x,
         const List<uint64_t> &x0) {
        const List<uint64_t> &x1 = x;
        const List<uint64_t> &x2 = x0;
        return merge_prog(ls0, x1, x2);
      },
      ls);
}

List<uint64_t> Sort::pair_merge_prog(uint64_t, uint64_t, const List<uint64_t> &,
                                     const List<uint64_t> &l_,
                                     List<uint64_t> l_0) {
  return merge(std::move(l_0), l_);
}

List<uint64_t> Sort::psort(const List<uint64_t> &l) {
  return div_conq_pair<uint64_t, List<uint64_t>>(
      List<uint64_t>::nil(),
      [](uint64_t a) { return List<uint64_t>::cons(a, List<uint64_t>::nil()); },
      [](uint64_t a1, uint64_t a2) -> List<uint64_t> {
        bool s = a1 <= a2;
        return s
            ? List<uint64_t>::cons(
                  a1, List<uint64_t>::cons(a2, List<uint64_t>::nil()))
            : List<uint64_t>::cons(
                  a2, List<uint64_t>::cons(a1, List<uint64_t>::nil()));
      },
      [](uint64_t a1, uint64_t a2, const List<uint64_t> &l0,
         const List<uint64_t> &x, const List<uint64_t> &x0) {
        const List<uint64_t> &x1 = x;
        const List<uint64_t> &x2 = x0;
        return pair_merge_prog(a1, a2, l0, x2, x1);
      },
      l);
}

List<uint64_t> Sort::qsort(const List<uint64_t> &l) {
  return div_conq_pivot<uint64_t, List<uint64_t>>(
      Compare_dec::le_dec,
      List<uint64_t>::nil(),
      [](uint64_t a, List<uint64_t>, const List<uint64_t> &x,
         const List<uint64_t> &x0) {
        const List<uint64_t> &x1 = x;
        const List<uint64_t> &x2 = x0;
        return merge(x1, List<uint64_t>::cons(a, x2));
      },
      l);
}

bool Compare_dec::le_gt_dec(uint64_t n, uint64_t m) { return n <= m; }

bool Compare_dec::le_dec(uint64_t n, uint64_t m) {
  bool s = le_gt_dec(n, m);
  if (s) {
    return true;
  }
  return false;
}
