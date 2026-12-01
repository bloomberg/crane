#include "global_array_conversions.h"

std::pair<uint64_t, List<uint64_t>>
Programs::nat_round_trip(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = [&]() {
    if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
      return std::make_shared<std::vector<uint64_t>>();
    } else {
      const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v());
      std::shared_ptr<std::vector<uint64_t>> arr =
          std::make_shared<std::vector<uint64_t>>(
              static_cast<std::size_t>(a1->length_onto(UINT64_C(1))), a0);
      ST::template write_from<uint64_t, uint64_t>(*arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  uint64_t n = static_cast<uint64_t>(std::as_const(*arr).size());
  return std::make_pair(
      n, ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr)));
}

std::pair<uint64_t, List<bool>>
Programs::bool_round_trip(const List<bool> &bs) {
  std::shared_ptr<std::valarray<bool>> arr = [&]() {
    if (std::holds_alternative<typename List<bool>::Nil>(bs.v())) {
      return std::make_shared<std::valarray<bool>>();
    } else {
      const auto &[a0, a1] = std::get<typename List<bool>::Cons>(bs.v());
      std::shared_ptr<std::valarray<bool>> arr =
          std::make_shared<std::valarray<bool>>(
              a0, static_cast<std::size_t>(a1->length_onto(UINT64_C(1))));
      ST::template write_from<bool, bool>(*arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  uint64_t n = static_cast<uint64_t>(std::as_const(*arr).size());
  return std::make_pair(
      n, ST::template array_to_list<bool, bool>(std::as_const(*arr)));
}

std::shared_ptr<std::valarray<bool>> Programs::bools_of(const List<bool> &bs) {
  if (std::holds_alternative<typename List<bool>::Nil>(bs.v())) {
    return std::make_shared<std::valarray<bool>>();
  } else {
    const auto &[a0, a1] = std::get<typename List<bool>::Cons>(bs.v());
    std::shared_ptr<std::valarray<bool>> arr =
        std::make_shared<std::valarray<bool>>(
            a0, static_cast<std::size_t>(a1->length_onto(UINT64_C(1))));
    ST::template write_from<bool, bool>(*arr, UINT64_C(1), *a1);
    return arr;
  }
}

std::shared_ptr<std::vector<uint64_t>> Programs::no_nats() {
  return std::make_shared<std::vector<uint64_t>>();
}

List<bool> Programs::negate_last(const List<bool> &bs) {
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
  return ST::template array_to_list<bool, bool>(std::as_const(*arr));
}

std::pair<uint64_t, List<uint64_t>> Programs::empty_nats() {
  std::shared_ptr<std::vector<uint64_t>> a = no_nats();
  uint64_t n = static_cast<uint64_t>(std::as_const(*a).size());
  return std::make_pair(
      n, ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*a)));
}

std::pair<uint64_t, List<bool>> Programs::empty_bools() {
  std::valarray<bool> a = std::valarray<bool>();
  uint64_t n = static_cast<uint64_t>(a.size());
  return std::make_pair(n, ST::template array_to_list<bool, bool>(a));
}

std::pair<uint64_t, List<uint64_t>>
GlobalArrayConversions::nat_round_trip(const List<uint64_t> &x0_) {
  return Programs::nat_round_trip(x0_);
}

std::pair<uint64_t, List<bool>>
GlobalArrayConversions::bool_round_trip(const List<bool> &x0_) {
  return Programs::bool_round_trip(x0_);
}

std::shared_ptr<std::valarray<bool>>
GlobalArrayConversions::bools_of(const List<bool> &x0_) {
  return Programs::bools_of(x0_);
}

std::shared_ptr<std::vector<uint64_t>> GlobalArrayConversions::no_nats() {
  return Programs::no_nats();
}

List<bool> GlobalArrayConversions::negate_last(const List<bool> &x0_) {
  return Programs::negate_last(x0_);
}

std::pair<uint64_t, List<uint64_t>> GlobalArrayConversions::empty_nats() {
  return Programs::empty_nats();
}

std::pair<uint64_t, List<bool>> GlobalArrayConversions::empty_bools() {
  return Programs::empty_bools();
}
