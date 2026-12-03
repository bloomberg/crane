#pragma once
/// @file

#include <type_traits>
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace List {
template <typename A, typename B, typename F>
  requires std::is_invocable_r_v<A, F &, A &&, const B &>
A fold_left(F &&f, const Datatypes::List<B> &l, A a0) {
  A cur_a0 = std::move(a0);
  const Datatypes::List<B> *cur_l = &l;
  while (const auto *c =
             std::get_if<typename Datatypes::List<B>::Cons>(&cur_l->v())) {
    const auto &[b, l0] = *c;
    cur_a0 = f(std::move(cur_a0), b);
    cur_l = l0.get();
  }
  return cur_a0;
}
} // namespace List
