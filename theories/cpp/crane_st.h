// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// ST and Global arrays (theories/Monads/ST.v, Global.v): an array is a
// std::vector<T>, shared through a std::shared_ptr where it outlives the
// function creating it, and read and written through a view: a std::span,
// or, for a std::vector<bool>, the vector itself.  These operations convert
// between an array and a generated List: the list type is a template
// argument, so the header does not depend on how a unit names it.

#pragma once

#include <cstddef>
#include <utility>
#include <variant>
#include <vector>

namespace crane::st {

// The elements of the list xs, in order.
template <class T, class L> std::vector<T> vector_of_list(const L &xs) {
  // Each element of xs, in order, given to f.  get_if is found by the
  // list's variant, a std::variant or a crane one (SharedVariant).
  auto walk = [&xs](auto f) {
    using std::get_if;
    for (const L *cur = &xs;;) {
      const auto *cell = get_if<typename L::Cons>(&cur->v());
      if (!cell) {
        return;
      }
      const auto &[head, tail] = *cell;
      f(head);
      cur = tail.get();
    }
  };
  std::size_t n = 0;
  walk([&n](const auto &) { ++n; });
  std::vector<T> result;
  result.reserve(n);
  walk([&result](const auto &head) { result.push_back(head); });
  return result;
}

// The elements of an array, in order, as the list type L: read through any
// view of it, or the vector itself.
template <class L, class A> L elems(const A &array) {
  L result = L::nil();
  for (std::size_t i = array.size(); i > 0; --i) {
    result = L::cons(array[i - 1], std::move(result));
  }
  return result;
}

} // namespace crane::st
