#include "boxed_element_rose_tree.h"

uint64_t BoxedElementRoseTree::size(const BoxedElementRoseTree::rose &r) {
  const auto &[_, ks] = std::get<BoxedElementRoseTree::rose::Node>(r.v());
  return [&]() {
    auto go_impl =
        [](auto &_self_go,
           const crane::list<crane::box<BoxedElementRoseTree::rose>> &l)
            -> uint64_t {
          if (l.empty()) {
            return 0;
          }
          const BoxedElementRoseTree::rose &k = l.front();
          crane::list<crane::box<BoxedElementRoseTree::rose>> t = l.tail();
          return size(k) + _self_go(_self_go, std::move(t));
        };
    auto go = [&](const crane::list<crane::box<BoxedElementRoseTree::rose>> &l)
        -> uint64_t { return go_impl(go_impl, l); };
    return go(ks);
  }() + 1;
}

uint64_t BoxedElementRoseTree::total(const BoxedElementRoseTree::rose &r) {
  const auto &[n, ks] = std::get<BoxedElementRoseTree::rose::Node>(r.v());
  return n + [&]() {
    auto go_impl =
        [](auto &_self_go,
           const crane::list<crane::box<BoxedElementRoseTree::rose>> &l)
            -> uint64_t {
          if (l.empty()) {
            return 0;
          }
          const BoxedElementRoseTree::rose &k = l.front();
          crane::list<crane::box<BoxedElementRoseTree::rose>> t = l.tail();
          return total(k) + _self_go(_self_go, std::move(t));
        };
    auto go = [&](const crane::list<crane::box<BoxedElementRoseTree::rose>> &l)
        -> uint64_t { return go_impl(go_impl, l); };
    return go(ks);
  }();
}

crane::list<uint64_t>
BoxedElementRoseTree::labels(const BoxedElementRoseTree::rose &r) {
  const auto &[n, ks] = std::get<BoxedElementRoseTree::rose::Node>(r.v());
  return crane::cons(
      n, ListDef::map<BoxedElementRoseTree::rose, uint64_t>(
             [](const BoxedElementRoseTree::rose &k) {
               const auto &[m, _] =
                   std::get<BoxedElementRoseTree::rose::Node>(k.v());
               return m;
             },
             ks));
}
