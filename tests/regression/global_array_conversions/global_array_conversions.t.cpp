// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "global_array_conversions.h"

#include <iostream>
#include <memory>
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

template <typename T> List<T> from_vector(const std::vector<T> &v) {
  List<T> out = List<T>::nil();
  for (auto it = v.rbegin(); it != v.rend(); ++it) {
    out = List<T>::cons(*it, out);
  }
  return out;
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

// An array of bools is a std::valarray<bool>, of nats a std::vector.
static_assert(std::is_same_v<decltype(&GlobalArrayConversions::bools_of),
                             std::shared_ptr<std::valarray<bool>> (*)(
                                 const List<bool> &)>);
static_assert(std::is_same_v<decltype(&GlobalArrayConversions::no_nats),
                             std::shared_ptr<std::vector<uint64_t>> (*)()>);

} // namespace

#define ASSERT(X) aSsErT(!(X), #X, __LINE__)

int main() {
  using V64 = std::vector<uint64_t>;
  using VB = std::vector<bool>;

  for (const V64 &v : {V64{}, V64{7}, V64{3, 1, 4, 1, 5, 9, 2, 6}}) {
    auto [n, ys] = GlobalArrayConversions::nat_round_trip(from_vector(v));
    ASSERT(n == v.size());
    ASSERT(to_vector(ys) == v);
  }

  for (const VB &v : {VB{}, VB{true}, VB{true, false, false, true, true}}) {
    auto [n, ys] = GlobalArrayConversions::bool_round_trip(from_vector(v));
    ASSERT(n == v.size());
    ASSERT(to_vector(ys) == v);
  }

  {
    auto arr = GlobalArrayConversions::bools_of(from_vector(VB{false, true}));
    ASSERT(arr->size() == 2);
    ASSERT(!(*arr)[0] && (*arr)[1]);
    ASSERT(GlobalArrayConversions::bools_of(List<bool>::nil())->size() == 0);
    ASSERT(GlobalArrayConversions::no_nats()->empty());
  }

  ASSERT(to_vector(GlobalArrayConversions::negate_last(List<bool>::nil())).empty());
  ASSERT((to_vector(GlobalArrayConversions::negate_last(
              from_vector(VB{true, true, true}))) == VB{true, true, false}));

  {
    auto [n, xs] = GlobalArrayConversions::empty_nats();
    ASSERT(n == 0);
    ASSERT(to_vector(xs).empty());
    auto [m, bs] = GlobalArrayConversions::empty_bools();
    ASSERT(m == 0);
    ASSERT(to_vector(bs).empty());
  }

  if (testStatus == 0) {
    std::cout << "All global_array_conversions tests passed!" << std::endl;
  }
  return testStatus;
}
