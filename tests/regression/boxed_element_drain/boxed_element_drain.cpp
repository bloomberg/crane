#include "boxed_element_drain.h"

uint64_t BoxedElementDrain::total(const BoxedElementDrain::rose &r) {
  const auto &[n, ks] = std::get<BoxedElementDrain::rose::Node>(r.v());
  return n + [&]() {
    auto go_impl = [](auto &_self_go,
                      const crane::list<crane::box<BoxedElementDrain::rose>> &l)
        -> uint64_t {
      if (l.empty()) {
        return 0;
      }
      const BoxedElementDrain::rose &k = l.front();
      crane::list<crane::box<BoxedElementDrain::rose>> t = l.tail();
      return total(k) + _self_go(_self_go, std::move(t));
    };
    auto go = [&](const crane::list<crane::box<BoxedElementDrain::rose>> &l)
        -> uint64_t { return go_impl(go_impl, l); };
    return go(ks);
  }();
}

BoxedElementDrain::rose BoxedElementDrain::spine(uint64_t d) {
  if (d == 0) {
    return rose::node(UINT64_C(1),
                      crane::list<crane::box<BoxedElementDrain::rose>>{});
  }
  uint64_t d_ = d - 1;
  return rose::node(
      UINT64_C(1),
      crane::cons(spine(d_),
                  crane::list<crane::box<BoxedElementDrain::rose>>{}));
}
