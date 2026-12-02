#include "st_arrays.h"

uint64_t array_simp_fixed_init() {
  std::vector<uint64_t> arr(6uz, UINT64_C(5));
  return arr[1];
}

std::pair<std::pair<uint64_t, uint64_t>, List<uint64_t>> array_simp_list() {
  std::shared_ptr<std::vector<uint64_t>> arr =
      ST::array_of_list<uint64_t>(List<uint64_t>::cons(
          UINT64_C(5),
          List<uint64_t>::cons(
              UINT64_C(4),
              List<uint64_t>::cons(
                  UINT64_C(3),
                  List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())))));
  uint64_t elem = (*arr)[0];
  List<uint64_t> lst = ST::array_to_list<uint64_t>(*arr);
  return std::make_pair(std::make_pair(elem, lst.length()), lst);
}

List<uint64_t> swap_first_and_last_list(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = ST::array_of_list<uint64_t>(xs);
  std::swap((*arr)[0],
            (*arr)[std::sub_sat<uint64_t>(xs.length(), UINT64_C(1))]);
  return ST::array_to_list<uint64_t>(*arr);
}

uint64_t STArrays::array_simp_fixed_init() { return ::array_simp_fixed_init(); }

std::pair<std::pair<uint64_t, uint64_t>, List<uint64_t>>
STArrays::array_simp_list() {
  return ::array_simp_list();
}

List<uint64_t> STArrays::swap_first_and_last_list(const List<uint64_t> &xs) {
  return ::swap_first_and_last_list(xs);
}

uint64_t STArrays::nth(uint64_t n, const List<uint64_t> &l, uint64_t default_) {
  if (n == 0) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
      return x;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<List<uint64_t>::Cons>(l.v());
      return nth(m, *l_, default_);
    }
  }
}
