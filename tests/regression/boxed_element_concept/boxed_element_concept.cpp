#include "boxed_element_concept.h"

uint64_t BoxedElementConcept::size(const BoxedElementConcept::rose &r) {
  const auto &[_, ks] = std::get<BoxedElementConcept::rose::Node>(r.v());
  return [&]() {
    auto go_impl =
        [](auto &_self_go,
           const crane::list<crane::box<BoxedElementConcept::rose>> &l)
            -> uint64_t {
          if (l.empty()) {
            return 0;
          }
          const BoxedElementConcept::rose &k = l.front();
          crane::list<crane::box<BoxedElementConcept::rose>> t = l.tail();
          return size(k) + _self_go(_self_go, std::move(t));
        };
    auto go = [&](const crane::list<crane::box<BoxedElementConcept::rose>> &l)
        -> uint64_t { return go_impl(go_impl, l); };
    return go(ks);
  }() + 1;
}

uint64_t BoxedElementConcept::Forest::count(
    const crane::list<crane::box<BoxedElementConcept::rose>> &l) {
  return List::fold_left<uint64_t, BoxedElementConcept::rose>(
      [](uint64_t n, const BoxedElementConcept::rose &r) {
        return n + size(r);
      },
      l,
      UINT64_C(0));
}

crane::list<crane::box<BoxedElementConcept::rose>>
BoxedElementConcept::Forest::children(const BoxedElementConcept::rose &r) {
  const auto &[_, ks] = std::get<BoxedElementConcept::rose::Node>(r.v());
  return ks;
}
