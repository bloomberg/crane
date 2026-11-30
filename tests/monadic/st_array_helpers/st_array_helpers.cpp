#include "st_array_helpers.h"

uint64_t STArrayHelpers::peek(std::span<const uint64_t> arr, uint64_t i) {
  return arr[i];
}

void STArrayHelpers::bump(std::span<uint64_t> arr, uint64_t i) {
  uint64_t v = arr[i];
  arr[i] = (v + 1);
}

void STArrayHelpers::middle(std::span<uint64_t> arr, uint64_t i) {
  arr[i] = UINT64_C(42);
}

void STArrayHelpers::outer(std::span<uint64_t> arr) {
  middle(arr, UINT64_C(0));
  middle(arr, UINT64_C(2));
}

void STArrayHelpers::swap_ends(std::span<uint64_t> arr, uint64_t last) {
  std::swap(arr[0], arr[last]);
}

std::shared_ptr<std::vector<uint64_t>>
STArrayHelpers::pick(bool b, std::shared_ptr<std::vector<uint64_t>> arr1,
                     std::shared_ptr<std::vector<uint64_t>> arr2) {
  if (b) {
    return arr1;
  }
  return arr2;
}

std::shared_ptr<std::vector<uint64_t>>
STArrayHelpers::write_then_pick(std::shared_ptr<std::vector<uint64_t>> arr1,
                                std::shared_ptr<std::vector<uint64_t>> arr2) {
  (*arr1)[UINT64_C(1)] = UINT64_C(7);
  return pick(true, std::move(arr1), std::move(arr2));
}

std::shared_ptr<std::vector<uint64_t>>
STArrayHelpers::keep(const std::shared_ptr<std::vector<uint64_t>> &arr) {
  (*arr)[UINT64_C(1)] = UINT64_C(7);
  return arr;
}

void STArrayHelpers::zero_from(std::span<uint64_t> arr, uint64_t i,
                               uint64_t n) {
  if (n <= 0) {
    return;
  }
  uint64_t m = n - 1;
  arr[i] = UINT64_C(0);
  zero_from(arr, (i + 1), m);
}

uint64_t STArrayHelpers::sum_from(std::span<const uint64_t> arr, uint64_t i,
                                  uint64_t n) {
  if (n <= 0) {
    return 0;
  }
  uint64_t m = n - 1;
  uint64_t x = arr[i];
  uint64_t r = sum_from(arr, (i + 1), m);
  return x + r;
}

void STArrayHelpers::write_and_refill(
    const std::shared_ptr<std::vector<uint64_t>> &arr, uint64_t v) {
  (*arr)[UINT64_C(0)] = v;
  std::ranges::fill(*arr, v);
}

void
STArrayHelpers::regrow_then_write(std::shared_ptr<std::vector<uint64_t>> &arr,
                                  uint64_t n) {
  arr = std::make_shared<std::vector<uint64_t>>(n, 0);
  (*arr)[UINT64_C(0)] = n;
}

void STArrayHelpers::flip(std::span<bool> arr, uint64_t i) {
  bool b = arr[i];
  arr[i] = !(b);
}

List<uint64_t> STArrayHelpers::helpers_list(const List<uint64_t> &xs) {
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
  bump(*arr, UINT64_C(1));
  outer(*arr);
  swap_ends(*arr, std::sub_sat<uint64_t>(xs.length(), UINT64_C(1)));
  return ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr));
}

std::pair<List<uint64_t>, List<uint64_t>>
STArrayHelpers::keep_list(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> arr =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(3));
  std::shared_ptr<std::vector<uint64_t>> other =
      std::make_shared<std::vector<uint64_t>>(2uz, UINT64_C(4));
  std::shared_ptr<std::vector<uint64_t>> picked =
      write_then_pick(keep(arr), other);
  (*picked)[UINT64_C(0)] = UINT64_C(8);
  List<uint64_t> elems =
      ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr));
  return std::make_pair(
      std::move(elems),
      ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*other)));
}

std::pair<uint64_t, List<uint64_t>> STArrayHelpers::refill_list(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> arr =
      std::make_shared<std::vector<uint64_t>>(3uz, UINT64_C(1));
  write_and_refill(arr, n);
  uint64_t first = peek(std::as_const(*arr), UINT64_C(0));
  return std::make_pair(first, ST::template array_to_list<uint64_t, uint64_t>(
                                   std::as_const(*arr)));
}

std::pair<uint64_t, List<uint64_t>> STArrayHelpers::loops_list(uint64_t n) {
  std::vector<uint64_t> arr(static_cast<std::size_t>(n), UINT64_C(2));
  zero_from(arr, UINT64_C(1), UINT64_C(2));
  uint64_t s = sum_from(arr, UINT64_C(0), n);
  return std::make_pair(s, ST::template array_to_list<uint64_t, uint64_t>(arr));
}

List<uint64_t> STArrayHelpers::regrow_list(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> arr =
      std::make_shared<std::vector<uint64_t>>(2uz, UINT64_C(5));
  regrow_then_write(arr, n);
  return ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr));
}

List<bool> STArrayHelpers::flip_list(const List<bool> &bs) {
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
  flip(*arr, UINT64_C(0));
  flip(*arr, UINT64_C(2));
  return ST::template array_to_list<bool, bool>(std::as_const(*arr));
}

std::pair<bool, List<bool>> STArrayHelpers::bools_filled(uint64_t n) {
  std::valarray<bool> arr(false, static_cast<std::size_t>(n));
  flip(arr, UINT64_C(1));
  bool b = arr[1];
  return std::make_pair(b, ST::template array_to_list<bool, bool>(arr));
}
