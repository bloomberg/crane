// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "st_bool_arrays.h"

#include <iostream>
#include <memory>
#include <span>
#include <type_traits>
#include <valarray>
#include <vector>

namespace {

int testStatus = 0;

void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;
    if (0 <= testStatus && testStatus <= 100) {
      ++testStatus;
    }
  }
}

template <typename T> std::vector<T> to_vector(const List<T> &l) {
  std::vector<T> out;
  const List<T> *cur = &l;
  while (const auto *cell = std::get_if<typename List<T>::Cons>(&cur->v())) {
    out.push_back(cell->a);
    if (!cell->l) {
      break;
    }
    cur = cell->l.get();
  }
  return out;
}

// Every array is viewed by a span, a bool array's (a std::valarray<bool>)
// included.
static_assert(
    std::is_same_v<decltype(&STBoolArrays::count_true),
                   uint64_t (*)(std::span<const bool>, uint64_t, uint64_t)>);
static_assert(std::is_same_v<decltype(&STBoolArrays::set_from),
                             void (*)(std::span<bool>, uint64_t, uint64_t)>);
static_assert(std::is_same_v<decltype(&STBoolArrays::ping_pong),
                             void (*)(std::span<bool>, std::span<bool>,
                                      uint64_t)>);
static_assert(std::is_same_v<decltype(&STBoolArrays::ping_pong_nat),
                             void (*)(std::span<uint64_t>, std::span<uint64_t>,
                                      uint64_t)>);
static_assert(std::is_same_v<decltype(&STBoolArrays::through_alias),
                             void (*)(std::span<bool>)>);
static_assert(
    std::is_same_v<decltype(&STBoolArrays::flip_keep),
                   std::shared_ptr<std::valarray<bool>> (*)(
                       const std::shared_ptr<std::valarray<bool>> &, uint64_t)>);

} // namespace

#define ASSERT(X) aSsErT(!(X), #X, __LINE__);

int main() {
  {
    auto [lists, k] = STBoolArrays::bools(8);
    auto [la, lb] = lists;
    ASSERT((to_vector(la) ==
            std::vector<bool>{false, true, false, true, false, true, false,
                              false}));
    ASSERT((to_vector(lb) ==
            std::vector<bool>{true, false, true, false, true, false, false,
                              false}));
    ASSERT(k == 3);
  }
  {
    auto [xa, lb] = STBoolArrays::nats(5);
    auto [x, la] = xa;
    ASSERT(x == 5);
    ASSERT((to_vector(la) == std::vector<uint64_t>{0, 1, 0, 1}));
    ASSERT((to_vector(lb) == std::vector<uint64_t>{1, 0, 1, 0}));
  }
  if (testStatus == 0) {
    std::cout << "All st_bool_arrays tests passed!" << std::endl;
  }
  return testStatus;
}
