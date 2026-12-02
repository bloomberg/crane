#include "global_array_conversions.h"

std::pair<uint64_t, List<uint64_t>>
Programs::nat_round_trip(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = ST::array_of_list<uint64_t>(xs);
  uint64_t n = static_cast<uint64_t>((*arr).size());
  return std::make_pair(n, ST::array_to_list<uint64_t>(*arr));
}

std::pair<uint64_t, List<bool>>
Programs::bool_round_trip(const List<bool> &bs) {
  std::shared_ptr<std::valarray<bool>> arr = [&]() {
    if (std::holds_alternative<List<bool>::Nil>(bs.v())) {
      return std::make_shared<std::valarray<bool>>();
    } else {
      const auto &[x, xs] = std::get<List<bool>::Cons>(bs.v());
      std::shared_ptr<std::valarray<bool>> arr =
          std::make_shared<std::valarray<bool>>(
              x, static_cast<std::size_t>(xs->length_onto(UINT64_C(1))));
      ST::write_from<bool>(*arr, 1, *xs);
      return arr;
    }
  }();
  uint64_t n = static_cast<uint64_t>((*arr).size());
  return std::make_pair(n, ST::array_to_list<bool>(*arr));
}

std::shared_ptr<std::valarray<bool>> Programs::bools_of(const List<bool> &bs) {
  if (std::holds_alternative<List<bool>::Nil>(bs.v())) {
    return std::make_shared<std::valarray<bool>>();
  } else {
    const auto &[x, xs] = std::get<List<bool>::Cons>(bs.v());
    std::shared_ptr<std::valarray<bool>> arr =
        std::make_shared<std::valarray<bool>>(
            x, static_cast<std::size_t>(xs->length_onto(UINT64_C(1))));
    ST::write_from<bool>(*arr, 1, *xs);
    return arr;
  }
}

std::shared_ptr<std::vector<uint64_t>> Programs::no_nats() {
  return std::make_shared<std::vector<uint64_t>>();
}

List<bool> Programs::negate_last(const List<bool> &bs) {
  std::shared_ptr<std::valarray<bool>> arr = bools_of(bs);
  uint64_t n = static_cast<uint64_t>((*arr).size());
  {
    if (n == 0) {
    } else {
      uint64_t i = n - 1;
      bool b = (*arr)[i];
      (*arr)[i] = !b;
    }
  }
  return ST::array_to_list<bool>(*arr);
}

std::pair<uint64_t, List<uint64_t>> Programs::empty_nats() {
  std::shared_ptr<std::vector<uint64_t>> a = no_nats();
  uint64_t n = static_cast<uint64_t>((*a).size());
  return std::make_pair(n, ST::array_to_list<uint64_t>(*a));
}

std::pair<uint64_t, List<bool>> Programs::empty_bools() {
  std::valarray<bool> a = std::valarray<bool>();
  uint64_t n = static_cast<uint64_t>(a.size());
  return std::make_pair(n, ST::array_to_list<bool>(a));
}

std::pair<uint64_t, List<uint64_t>>
GlobalArrayConversions::nat_round_trip(const List<uint64_t> &xs) {
  return Programs::nat_round_trip(xs);
}

std::pair<uint64_t, List<bool>>
GlobalArrayConversions::bool_round_trip(const List<bool> &bs) {
  return Programs::bool_round_trip(bs);
}

std::shared_ptr<std::valarray<bool>>
GlobalArrayConversions::bools_of(const List<bool> &bs) {
  return Programs::bools_of(bs);
}

std::shared_ptr<std::vector<uint64_t>> GlobalArrayConversions::no_nats() {
  return Programs::no_nats();
}

List<bool> GlobalArrayConversions::negate_last(const List<bool> &bs) {
  return Programs::negate_last(bs);
}

std::pair<uint64_t, List<uint64_t>> GlobalArrayConversions::empty_nats() {
  return Programs::empty_nats();
}

std::pair<uint64_t, List<bool>> GlobalArrayConversions::empty_bools() {
  return Programs::empty_bools();
}
