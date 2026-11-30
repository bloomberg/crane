// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "st_array_locals.h"

#include <iostream>
#include <memory>
#include <span>
#include <type_traits>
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

template <typename T> List<T> from_vector(const std::vector<T> &v) {
  List<T> out = List<T>::nil();
  for (std::size_t i = v.size(); i > 0; --i) {
    out = List<T>::cons(v[i - 1], std::move(out));
  }
  return out;
}

// Callees take spans; an array that escapes is the shared vector.
static_assert(
    std::is_same_v<decltype(&STArrayLocals::sum_from),
                   uint64_t (*)(std::span<const uint64_t>, uint64_t, uint64_t)>);
static_assert(std::is_same_v<decltype(&STArrayLocals::squares_from),
                             void (*)(std::span<uint64_t>, uint64_t, uint64_t)>);
static_assert(std::is_same_v<decltype(&STArrayLocals::make_filled),
                             std::shared_ptr<std::vector<uint64_t>> (*)(
                                 uint64_t, uint64_t)>);

} // namespace

#define ASSERT(X) aSsErT(!(X), #X, __LINE__);

int main() {
  ASSERT(STArrayLocals::sum_squares(4) == 14);
  {
    auto [s, ys] = STArrayLocals::reversed_sum(
        from_vector<uint64_t>({1, 2, 3}));
    ASSERT(s == 6);
    ASSERT((to_vector(ys) == std::vector<uint64_t>{3, 2, 1}));
  }
  ASSERT((to_vector(STArrayLocals::escaped(3)) ==
          std::vector<uint64_t>{1, 7, 7}));
  ASSERT(STArrayLocals::aliased(2) == 9);
  ASSERT(STArrayLocals::captured(4, from_vector<uint64_t>({1, 3})) == 2);
  {
    auto [a, b] = STArrayLocals::nested(2);
    ASSERT(a == 5);
    ASSERT(b == 5);
  }
  if (testStatus == 0) {
    std::cout << "All st_array_locals tests passed!" << std::endl;
  }
  return testStatus;
}
