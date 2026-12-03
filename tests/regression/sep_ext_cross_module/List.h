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
  if (std::holds_alternative<typename Datatypes::List<B>::Nil>(l.v())) {
    return a0;
  }
  const auto &[b, l0] = std::get<typename Datatypes::List<B>::Cons>(l.v());
  return fold_left<A, B>(f, *l0, f(std::move(a0), b));
}
} // namespace List
