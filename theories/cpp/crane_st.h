// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// ST and Global arrays (theories/Monads/ST.v, Global.v): an array is a
// standard contiguous container -- a std::vector, a std::valarray<bool> --
// shared through a std::shared_ptr where it outlives the function creating
// it, and read and written through a std::span.  These operations build
// arrays and convert between an array and a generated List: the container
// and the list type are template arguments, so the header depends on
// neither.

#pragma once

#include <cstddef>
#include <memory>
#include <utility>
#include <variant>

namespace crane::st {

// Each element of the list xs, in order, given to f.  get_if is found by
// the list's variant, a std::variant or a crane one (SharedVariant).
template <class L, class F> void each(const L &xs, F f) {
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
}

// The container C holding the elements of the list xs, in order: appended
// to a container that grows, written into one built at their count.
template <class C, class L> C of_list(const L &xs) {
  std::size_t n = 0;
  each(xs, [&n](const auto &) { ++n; });
  if constexpr (requires(C &c, const typename C::value_type &v) {
                  c.push_back(v);
                }) {
    C result;
    result.reserve(n);
    each(xs, [&result](const auto &head) { result.push_back(head); });
    return result;
  } else {
    C result(n);
    std::size_t i = 0;
    each(xs, [&](const auto &head) { result[i++] = head; });
    return result;
  }
}

// A fresh shared container P, a std::shared_ptr, of n copies of d.  A
// standard sequence container, allocator-aware, is built from (count,
// value); a std::valarray, which is not one, from (value, count).
template <class P, class T> P make_filled(std::size_t n, const T &d) {
  using C = typename P::element_type;
  if constexpr (requires { typename C::allocator_type; }) {
    return std::make_shared<C>(n, d);
  } else {
    return std::make_shared<C>(d, n);
  }
}

// A fresh shared container P, a std::shared_ptr, holding the elements of
// the list xs, in order.
template <class P, class L> P make_of_list(const L &xs) {
  using C = typename P::element_type;
  return std::make_shared<C>(of_list<C>(xs));
}

// The elements of an array, in order, as the list type L: read through any
// view of it, or the container itself.
template <class L, class A> L elems(const A &array) {
  L result = L::nil();
  for (std::size_t i = array.size(); i > 0; --i) {
    result = L::cons(array[i - 1], std::move(result));
  }
  return result;
}

} // namespace crane::st
