#pragma once
/// @file

#include <type_traits>
#include <variant>

#include "Datatypes.h"

namespace ListDef {
template <typename A, typename B, typename F>
  requires std::is_invocable_r_v<B, F &, const A &>
Datatypes::List<B> map(F &&f, const Datatypes::List<A> &l) {
  if (std::holds_alternative<typename Datatypes::List<A>::Nil>(l.v())) {
    return Datatypes::List<B>::nil();
  }
  const auto &[a, l0] = std::get<typename Datatypes::List<A>::Cons>(l.v());
  return Datatypes::List<B>::cons(f(a), map<A, B>(f, *l0));
}
} // namespace ListDef
