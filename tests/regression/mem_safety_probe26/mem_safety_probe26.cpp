#include "mem_safety_probe26.h"

MemSafetyProbe26::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe26::build_tree_closures(const MemSafetyProbe26::tree &t) {
  if (std::holds_alternative<MemSafetyProbe26::tree::Leaf>(t.v())) {
    return mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
  } else {
    const auto &[l, v, r] = std::get<MemSafetyProbe26::tree::Node>(t.v());
    const MemSafetyProbe26::tree &l_value = *l;
    const MemSafetyProbe26::tree &r_value = *r;
    return mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
        [=, l_value = l_value, r_value = r_value](uint64_t x) {
          return x + l_value.tree_sum() + v + r_value.tree_sum();
        },
        mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
  }
}

uint64_t MemSafetyProbe26::apply_first_closure(
    const MemSafetyProbe26::mylist<crane::fn<uint64_t(uint64_t)>> &l,
    uint64_t x) {
  if (std::holds_alternative<
          MemSafetyProbe26::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(l.v())) {
    return x;
  } else {
    const auto &[f, _] = std::get<
        MemSafetyProbe26::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(l.v());
    return f(x);
  }
}
