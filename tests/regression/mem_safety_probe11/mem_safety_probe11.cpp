#include "mem_safety_probe11.h"

uint64_t MemSafetyProbe11::sum_fns(
    const MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>> &l) {
  if (std::holds_alternative<
          MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(l.v())) {
    return 0;
  } else {
    const auto &[f, rest] = std::get<
        MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(l.v());
    return f(UINT64_C(0)) + sum_fns(*rest);
  }
}

MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe11::collect_dual_captures(
    const MemSafetyProbe11::tree &t,
    MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  if (std::holds_alternative<MemSafetyProbe11::tree::Leaf>(t.v())) {
    return acc;
  } else {
    const auto &[l, _, r] = std::get<MemSafetyProbe11::tree::Node>(t.v());
    const MemSafetyProbe11::tree &l_value = *l;
    const MemSafetyProbe11::tree &r_value = *r;
    crane::fn<uint64_t(uint64_t)> f =
        [=, l_value = l_value, r_value = r_value](uint64_t) {
          return l_value.tree_sum() + r_value.tree_sum();
        };
    return collect_dual_captures(
        l_value, collect_dual_captures(
                     r_value, mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                                  std::move(f), std::move(acc))));
  }
}

MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe11::capture_tails(
    const MemSafetyProbe11::mylist<uint64_t> &l,
    MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  if (std::holds_alternative<MemSafetyProbe11::mylist<uint64_t>::Mynil>(l.v())) {
    return acc;
  } else {
    const auto &[x, xs] =
        std::get<MemSafetyProbe11::mylist<uint64_t>::Mycons>(l.v());
    const MemSafetyProbe11::mylist<uint64_t> &xs_value = *xs;
    crane::fn<uint64_t(uint64_t)> f =
        [=, xs_value = xs_value](uint64_t) { return x + xs_value.length(); };
    return capture_tails(
        xs_value, mylist<crane::fn<uint64_t(uint64_t)>>::mycons(std::move(f),
                                                                std::move(acc)));
  }
}

MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe11::triple_use_tree(
    const MemSafetyProbe11::tree &t,
    MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  if (std::holds_alternative<MemSafetyProbe11::tree::Leaf>(t.v())) {
    return acc;
  } else {
    const auto &[l, _, r] = std::get<MemSafetyProbe11::tree::Node>(t.v());
    const MemSafetyProbe11::tree &l_value = *l;
    const MemSafetyProbe11::tree &r_value = *r;
    crane::fn<uint64_t(uint64_t)> fl =
        [=, l_value = l_value](uint64_t) { return l_value.tree_sum(); };
    crane::fn<uint64_t(uint64_t)> fr =
        [=, r_value = r_value](uint64_t) { return r_value.tree_sum(); };
    return triple_use_tree(
        l_value, triple_use_tree(
                     r_value, mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                                  std::move(fr),
                                  mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                                      std::move(fl), std::move(acc)))));
  }
}

MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe11::dual_accum(
    const MemSafetyProbe11::mylist<uint64_t> &l, uint64_t sum_acc,
    MemSafetyProbe11::mylist<crane::fn<uint64_t(uint64_t)>> fn_acc) {
  if (std::holds_alternative<MemSafetyProbe11::mylist<uint64_t>::Mynil>(l.v())) {
    return fn_acc;
  } else {
    const auto &[x, xs] =
        std::get<MemSafetyProbe11::mylist<uint64_t>::Mycons>(l.v());
    const MemSafetyProbe11::mylist<uint64_t> &xs_value = *xs;
    uint64_t new_sum = sum_acc + x;
    crane::fn<uint64_t(uint64_t)> f = [=](uint64_t) { return new_sum; };
    return dual_accum(xs_value, new_sum,
                      mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                          std::move(f), std::move(fn_acc)));
  }
}
