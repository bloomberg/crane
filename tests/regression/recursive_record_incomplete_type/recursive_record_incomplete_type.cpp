#include "recursive_record_incomplete_type.h"

uint64_t RecursiveRecordIncompleteType::key(
    const RecursiveRecordIncompleteType::cell &c) {
  const auto &[key0, _] =
      std::get<RecursiveRecordIncompleteType::cell::MkCell>(c.v());
  return key0;
}

List<RecursiveRecordIncompleteType::cell> RecursiveRecordIncompleteType::kids(
    const RecursiveRecordIncompleteType::cell &c) {
  const auto &[_, kids0] =
      std::get<RecursiveRecordIncompleteType::cell::MkCell>(c.v());
  return *kids0;
}

uint64_t RecursiveRecordIncompleteType::csum(
    const RecursiveRecordIncompleteType::cell &c) {
  return key(c) + [&]() {
    auto go_impl =
        [](auto &_self_go,
           const List<RecursiveRecordIncompleteType::cell> &l) -> uint64_t {
          if (std::holds_alternative<
                  List<RecursiveRecordIncompleteType::cell>::Nil>(l.v())) {
            return 0;
          } else {
            const auto &[x, r] = std::get<
                List<RecursiveRecordIncompleteType::cell>::Cons>(l.v());
            return csum(x) + _self_go(_self_go, *r);
          }
        };
    auto go =
        [&](const List<RecursiveRecordIncompleteType::cell> &l) -> uint64_t {
          return go_impl(go_impl, l);
        };
    return go(kids(c));
  }();
}

uint64_t RecursiveRecordIncompleteType::run(uint64_t n) {
  List<RecursiveRecordIncompleteType::cell> ks = List<
      RecursiveRecordIncompleteType::cell>::cons(
      cell::mkcell(n, List<RecursiveRecordIncompleteType::cell>::nil()),
      List<RecursiveRecordIncompleteType::cell>::cons(
          cell::mkcell(n + 1, List<RecursiveRecordIncompleteType::cell>::nil()),
          List<RecursiveRecordIncompleteType::cell>::cons(
              cell::mkcell(n + 1 + 1,
                           List<RecursiveRecordIncompleteType::cell>::nil()),
              List<RecursiveRecordIncompleteType::cell>::nil())));
  uint64_t a = csum(cell::mkcell(UINT64_C(1), ks));
  uint64_t b = csum(cell::mkcell(UINT64_C(2), std::move(ks)));
  return a + b;
}
