#include "global_arrays.h"

void GlobalArrays::fill_squares(std::span<uint64_t> arr, uint64_t k) {
  if (k <= 0) {
    return;
  }
  uint64_t k_ = k - 1;
  arr[k_] = (k_ * k_);
  fill_squares(arr, k_);
}

List<uint64_t> GlobalArrays::squares(uint64_t n) {
  std::vector<uint64_t> arr(static_cast<std::size_t>(n), UINT64_C(0));
  fill_squares(arr, n);
  return Global::template array_to_list<nat_ref_class, uint64_t, uint64_t>(arr);
}

uint64_t GlobalArrays::sum_cells(std::span<const uint64_t> arr, uint64_t k,
                                 uint64_t acc) {
  if (k <= 0) {
    return acc;
  }
  uint64_t k_ = k - 1;
  uint64_t x = arr[k_];
  return sum_cells(arr, k_, acc + x);
}

uint64_t GlobalArrays::sum_list(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = [&]() {
    if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
      return std::make_shared<std::vector<uint64_t>>();
    } else {
      const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v());
      std::shared_ptr<std::vector<uint64_t>> arr =
          std::make_shared<std::vector<uint64_t>>(
              static_cast<std::size_t>(a1->length_onto(UINT64_C(1))), a0);
      Global::template write_from<nat_ref_class, uint64_t, uint64_t>(
          *arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  return sum_cells(std::as_const(*arr), xs.length(), UINT64_C(0));
}

List<uint64_t> GlobalArrays::swap_ends(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = [&]() {
    if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
      return std::make_shared<std::vector<uint64_t>>();
    } else {
      const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v());
      std::shared_ptr<std::vector<uint64_t>> arr =
          std::make_shared<std::vector<uint64_t>>(
              static_cast<std::size_t>(a1->length_onto(UINT64_C(1))), a0);
      Global::template write_from<nat_ref_class, uint64_t, uint64_t>(
          *arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  std::swap((*arr)[0],
            (*arr)[std::sub_sat<uint64_t>(xs.length(), UINT64_C(1))]);
  return Global::template array_to_list<nat_ref_class, uint64_t, uint64_t>(
      std::as_const(*arr));
}

std::pair<uint64_t, uint64_t> GlobalArrays::write_then_read() {
  std::vector<uint64_t> arr(3uz, UINT64_C(7));
  arr[UINT64_C(1)] = UINT64_C(42);
  uint64_t a = arr[1];
  uint64_t b = arr[2];
  return std::make_pair(a, b);
}

uint64_t GlobalArrays::array_then_ref() {
  std::vector<uint64_t> arr(2uz, UINT64_C(1));
  std::shared_ptr<uint64_t> r = std::make_shared<uint64_t>(UINT64_C(5));
  arr[UINT64_C(0)] = UINT64_C(9);
  uint64_t x = *r;
  uint64_t y = arr[0];
  return x + y;
}
