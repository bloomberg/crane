#include "global_hash_table_test.h"

void insert_squares(t<uint64_t, uint64_t> tbl, const List<uint64_t> &ks) {
  ST::for_each_with<uint64_t, std::monostate>(
      ks, std::monostate{},
      [=, tbl = std::move(tbl)](std::monostate, uint64_t k) {
        STHashTable::insert<hashable_nat, uint64_t, uint64_t>(tbl, k, k * k);
        return std::monostate{};
      });
}

std::pair<std::pair<std::pair<uint64_t, std::optional<uint64_t>>,
                    std::optional<uint64_t>>,
          List<std::pair<uint64_t, uint64_t>>> growth(uint64_t n) {
  t<uint64_t, uint64_t> tbl = STHashTable::new_sized<uint64_t, uint64_t>(2);
  insert_squares(tbl, ListDef::seq(0, n));
  uint64_t s = STHashTable::size<uint64_t, uint64_t>(tbl);
  std::optional<uint64_t> a =
      STHashTable::lookup<hashable_nat, uint64_t, uint64_t>(tbl, UINT64_C(7));
  std::optional<uint64_t> b =
      STHashTable::lookup<hashable_nat, uint64_t, uint64_t>(tbl, n);
  return std::make_pair(std::make_pair(std::make_pair(s, a), b),
                        STHashTable::to_list<uint64_t, uint64_t>(tbl));
}

std::pair<
    std::pair<std::pair<std::pair<std::optional<uint64_t>, uint64_t>, uint64_t>,
              std::optional<uint64_t>>,
    uint64_t> delete_reinsert() {
  t<uint64_t, uint64_t> tbl = STHashTable::new_<uint64_t, uint64_t>();
  insert_squares(
      tbl, List<uint64_t>::cons(
               UINT64_C(1),
               List<uint64_t>::cons(
                   UINT64_C(2),
                   List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))));
  STHashTable::delete_<hashable_nat, uint64_t, uint64_t>(tbl, UINT64_C(2));
  std::optional<uint64_t> gone =
      STHashTable::lookup<hashable_nat, uint64_t, uint64_t>(tbl, UINT64_C(2));
  uint64_t s1 = STHashTable::size<uint64_t, uint64_t>(tbl);
  STHashTable::delete_<hashable_nat, uint64_t, uint64_t>(tbl, UINT64_C(2));
  uint64_t s2 = STHashTable::size<uint64_t, uint64_t>(tbl);
  STHashTable::insert<hashable_nat, uint64_t, uint64_t>(tbl, UINT64_C(2),
                                                        UINT64_C(100));
  std::optional<uint64_t> back =
      STHashTable::lookup<hashable_nat, uint64_t, uint64_t>(tbl, UINT64_C(2));
  uint64_t s3 = STHashTable::size<uint64_t, uint64_t>(tbl);
  return std::make_pair(
      std::make_pair(std::make_pair(std::make_pair(gone, s1), s2), back), s3);
}

void bump(const t<uint64_t, uint64_t> &tbl, uint64_t k) {
  STHashTable::alter<hashable_nat, uint64_t, uint64_t>(
      tbl, k, [](std::optional<uint64_t> o) -> std::optional<uint64_t> {
        return o.has_value() ? std::make_optional<uint64_t>(*o + 1)
                             : std::make_optional<uint64_t>(UINT64_C(1));
      });
}

std::pair<uint64_t, List<std::pair<uint64_t, uint64_t>>>
counts(const List<uint64_t> &xs) {
  t<uint64_t, uint64_t> tbl = STHashTable::new_sized<uint64_t, uint64_t>(1);
  ST::for_each_with<uint64_t, std::monostate>(xs, std::monostate{},
                                              [=](std::monostate, uint64_t x) {
                                                bump(tbl, x);
                                                return std::monostate{};
                                              });
  STHashTable::alter<hashable_nat, uint64_t, uint64_t>(
      tbl, UINT64_C(0),
      [](std::optional<uint64_t>) { return std::optional<uint64_t>(); });
  uint64_t s = STHashTable::size<uint64_t, uint64_t>(tbl);
  return std::make_pair(s, STHashTable::to_list<uint64_t, uint64_t>(tbl));
}

std::pair<std::pair<uint64_t, uint64_t>, List<std::pair<uint64_t, uint64_t>>>
fold_iter(const List<std::pair<uint64_t, uint64_t>> &kvs) {
  t<uint64_t, uint64_t> tbl =
      STHashTable::of_list<hashable_nat, uint64_t, uint64_t>(kvs);
  uint64_t s = STHashTable::size<uint64_t, uint64_t>(tbl);
  uint64_t total = STHashTable::fold<uint64_t, uint64_t, uint64_t>(
      [](uint64_t acc, uint64_t, uint64_t v) { return acc + v; },
      UINT64_C(0),
      tbl);
  t<uint64_t, uint64_t> copy = STHashTable::new_<uint64_t, uint64_t>();
  STHashTable::iter<uint64_t, uint64_t>(
      [=](uint64_t k, uint64_t v) {
        STHashTable::insert<hashable_nat, uint64_t, uint64_t>(copy, k, 2 * v);
        return std::monostate{};
      },
      tbl);
  return std::make_pair(std::make_pair(s, total),
                        STHashTable::to_list<uint64_t, uint64_t>(copy));
}

std::pair<uint64_t, uint64_t> distinct_and_size(const List<uint64_t> &xs) {
  t<uint64_t, uint64_t> tbl = STHashTable::new_sized<uint64_t, uint64_t>(1);
  std::shared_ptr<uint64_t> fresh = std::make_shared<uint64_t>(UINT64_C(0));
  ST::for_each_with<uint64_t, std::monostate>(
      xs, std::monostate{}, [=](std::monostate, uint64_t x) {
        std::optional<uint64_t> o =
            STHashTable::lookup<hashable_nat, uint64_t, uint64_t>(tbl, x);
        [&]() -> void {
          if (o.has_value()) {
            return;
          }
          uint64_t n = *fresh;
          *fresh = n + 1;
          return;
        }();
        bump(tbl, x);
        return std::monostate{};
      });
  uint64_t d = *fresh;
  uint64_t s = STHashTable::size<uint64_t, uint64_t>(tbl);
  return std::make_pair(d, s);
}

std::pair<std::pair<std::pair<uint64_t, std::optional<uint64_t>>,
                    std::optional<uint64_t>>,
          List<std::pair<uint64_t, uint64_t>>>
GlobalHashTableTest::growth(uint64_t n) {
  return ::growth(n);
}

std::pair<
    std::pair<std::pair<std::pair<std::optional<uint64_t>, uint64_t>, uint64_t>,
              std::optional<uint64_t>>,
    uint64_t> GlobalHashTableTest::delete_reinsert() {
  return ::delete_reinsert();
}

std::pair<uint64_t, List<std::pair<uint64_t, uint64_t>>>
GlobalHashTableTest::counts(const List<uint64_t> &xs) {
  return ::counts(xs);
}

std::pair<std::pair<uint64_t, uint64_t>, List<std::pair<uint64_t, uint64_t>>>
GlobalHashTableTest::fold_iter(const List<std::pair<uint64_t, uint64_t>> &kvs) {
  return ::fold_iter(kvs);
}

std::pair<uint64_t, uint64_t>
GlobalHashTableTest::distinct_and_size(const List<uint64_t> &xs) {
  return ::distinct_and_size(xs);
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, seq(start + 1, len0));
}
