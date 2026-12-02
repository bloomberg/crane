#pragma once
/// @file

#include <variant>

#include "Datatypes.h"

namespace List {
/// Head and tail
template <typename A> A hd(A default_, const Datatypes::List<A> &l) {
  if (std::holds_alternative<typename Datatypes::List<A>::Nil>(l.v())) {
    return default_;
  } else {
    const auto &[x, _] = std::get<typename Datatypes::List<A>::Cons>(l.v());
    return x;
  }
}
} // namespace List
