#pragma once
/// @file

#include <type_traits>
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace List {
template <typename A, typename B, typename F0>
  requires std::is_invocable_r_v<A, F0 &, A &&, const B &>
A fold_left(F0 &&f, const Datatypes::List<B> &l, A a0) {
  // Tail recursion as a loop.
  A cur_a0 = std::move(a0);
  const Datatypes::List<B> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<typename Datatypes::List<B>::Nil>(cur_l->v())) {
      return cur_a0;
    } else {
      const auto &[b, l0] =
          std::get<typename Datatypes::List<B>::Cons>(cur_l->v());
      cur_a0 = f(std::move(cur_a0), b);
      cur_l = l0.get();
    }
  }
}
} // namespace List
