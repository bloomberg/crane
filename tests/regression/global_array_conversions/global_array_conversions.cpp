#include "global_array_conversions.h"

/// The length of the array made from xs, and its elements.
std::pair<uint64_t, List<uint64_t>>
GlobalArrayConversions::nat_round_trip(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = [&]() {
    if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
      return std::make_shared<std::vector<uint64_t>>();
    } else {
      const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v());
      std::shared_ptr<std::vector<uint64_t>> arr =
          std::make_shared<std::vector<uint64_t>>(
              static_cast<std::size_t>((a1->length() + 1)), a0);
      Global::template write_from<nat_ref_class, uint64_t, uint64_t>(
          *arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  uint64_t n = static_cast<uint64_t>(std::as_const(*arr).size());
  return std::make_pair(
      n, Global::template array_to_list<nat_ref_class, uint64_t, uint64_t>(
             std::as_const(*arr)));
}

/// nat_round_trip for bools.
std::pair<uint64_t, List<bool>>
GlobalArrayConversions::bool_round_trip(const List<bool> &bs) {
  std::shared_ptr<std::valarray<bool>> arr = [&]() {
    if (std::holds_alternative<typename List<bool>::Nil>(bs.v())) {
      return std::make_shared<std::valarray<bool>>();
    } else {
      const auto &[a0, a1] = std::get<typename List<bool>::Cons>(bs.v());
      std::shared_ptr<std::valarray<bool>> arr =
          std::make_shared<std::valarray<bool>>(
              a0, static_cast<std::size_t>((a1->length() + 1)));
      Global::template write_from<nat_ref_class, uint64_t, bool>(
          *arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  uint64_t n = static_cast<uint64_t>(std::as_const(*arr).size());
  return std::make_pair(
      n, Global::template array_to_list<nat_ref_class, uint64_t, bool>(
             std::as_const(*arr)));
}

/// A fresh array holding bs, returned: the canonical
/// std::shared_ptr<std::valarray<bool>>.
std::shared_ptr<std::valarray<bool>>
GlobalArrayConversions::bools_of(const List<bool> &bs) {
  if (std::holds_alternative<typename List<bool>::Nil>(bs.v())) {
    return std::make_shared<std::valarray<bool>>();
  } else {
    const auto &[a0, a1] = std::get<typename List<bool>::Cons>(bs.v());
    std::shared_ptr<std::valarray<bool>> arr =
        std::make_shared<std::valarray<bool>>(
            a0, static_cast<std::size_t>((a1->length() + 1)));
    Global::template write_from<nat_ref_class, uint64_t, bool>(*arr,
                                                               UINT64_C(1),
                                                               *a1);
    return arr;
  }
}

/// An empty array of nats, returned.
std::shared_ptr<std::vector<uint64_t>> GlobalArrayConversions::no_nats() {
  return std::make_shared<std::vector<uint64_t>>();
}

/// The array bools_of returns, its last cell negated, read back.
List<bool> GlobalArrayConversions::negate_last(const List<bool> &bs) {
  std::shared_ptr<std::valarray<bool>> arr = bools_of(bs);
  uint64_t n = static_cast<uint64_t>(std::as_const(*arr).size());
  [&]() -> void {
    if (n <= 0) {
      return;
    }
    uint64_t i = n - 1;
    bool b = std::as_const(*arr)[i];
    (*arr)[i] = !(b);
    return;
  }();
  return Global::template array_to_list<nat_ref_class, uint64_t, bool>(
      std::as_const(*arr));
}

/// The length and elements of the empty array no_nats returns.
std::pair<uint64_t, List<uint64_t>> GlobalArrayConversions::empty_nats() {
  std::shared_ptr<std::vector<uint64_t>> a = no_nats();
  uint64_t n = static_cast<uint64_t>(std::as_const(*a).size());
  return std::make_pair(
      n, Global::template array_to_list<nat_ref_class, uint64_t, uint64_t>(
             std::as_const(*a)));
}

/// The length and elements of a local empty array of bools.
std::pair<uint64_t, List<bool>> GlobalArrayConversions::empty_bools() {
  std::valarray<bool> a = std::valarray<bool>();
  uint64_t n = static_cast<uint64_t>(a.size());
  return std::make_pair(
      n, Global::template array_to_list<nat_ref_class, uint64_t, bool>(a));
}
