// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
// crane_list.h -- building a program's list from hand-written C++, whatever
// type lists are mapped to and whatever name the generated one has.
#pragma once
#include <utility>

namespace crane {

// Puts `x` in front of `list`: the generated list type's own `cons`, or
// `push_front` of a container a mapping gives lists (Mapping/DequeList.v).
template <typename L, typename T>
void push_front(L &list, T x) {
  if constexpr (requires { L::cons(std::move(x), std::move(list)); })
    list = L::cons(std::move(x), std::move(list));
  else
    list.push_front(std::move(x));
}

} // namespace crane
