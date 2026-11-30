#include "st_arrays.h"

uint64_t array_simp_fixed_init() {
  std::vector<uint64_t> arr(6uz, UINT64_C(5));
  return arr[1];
}

std::pair<std::pair<uint64_t, uint64_t>, List<uint64_t>> array_simp_list() {
  uint64_t _lc1_x = 5;
  List<uint64_t> _lc1_xs = List<uint64_t>::cons(
      UINT64_C(4),
      List<uint64_t>::cons(
          UINT64_C(3),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())));
  std::shared_ptr<std::vector<uint64_t>> _lc1_arr =
      std::make_shared<std::vector<uint64_t>>(
          static_cast<std::size_t>(_lc1_xs.length_onto(UINT64_C(1))), _lc1_x);
  ST::template write_from<uint64_t, uint64_t>(*_lc1_arr, UINT64_C(1),
                                              std::move(_lc1_xs));
  std::shared_ptr<std::vector<uint64_t>> arr = std::move(_lc1_arr);
  uint64_t elem = std::as_const(*arr)[0];
  List<uint64_t> lst =
      ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr));
  return std::make_pair(std::make_pair(elem, lst.length()), lst);
}

List<uint64_t> swap_first_and_last_list(const List<uint64_t> &xs) {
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
  std::swap((*arr)[0],
            (*arr)[std::sub_sat<uint64_t>(xs.length(), UINT64_C(1))]);
  return ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr));
}

uint64_t STArrays::array_simp_fixed_init() { return ::array_simp_fixed_init(); }

std::pair<std::pair<uint64_t, uint64_t>, List<uint64_t>>
STArrays::array_simp_list() {
  return ::array_simp_list();
}

List<uint64_t> STArrays::swap_first_and_last_list(const List<uint64_t> &x0_) {
  return ::swap_first_and_last_list(x0_);
}

uint64_t STArrays::nth(uint64_t n, const List<uint64_t> &l, uint64_t default0) {
  if (n <= 0) {
    if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
      return default0;
    } else {
      const auto &[a0, _] = std::get<typename List<uint64_t>::Cons>(l.v());
      return a0;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
      return default0;
    } else {
      const auto &[_, a10] = std::get<typename List<uint64_t>::Cons>(l.v());
      return nth(m, *a10, default0);
    }
  }
}
