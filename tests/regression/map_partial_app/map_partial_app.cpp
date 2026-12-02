#include "map_partial_app.h"

uint64_t MapPartialApp::tree_sum(const MapPartialApp::tree &t) {
  if (std::holds_alternative<MapPartialApp::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, v, r] = std::get<MapPartialApp::tree::Node>(t.v());
    return tree_sum(*l) + v + tree_sum(*r);
  }
}

MapPartialApp::tree MapPartialApp::wrap(const MapPartialApp::tree &t,
                                        uint64_t v) {
  return tree::node(t, v, tree::leaf());
}

uint64_t MapPartialApp::sum_list(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    return x + sum_list(*rest);
  }
}
