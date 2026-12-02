// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#pragma once
#include <cstddef>
#include <utility>

namespace crane {

// Rocq's [PrimString.max_length], 2^24 - 5.
inline constexpr std::size_t pstring_max_length = 16777211;

// Rocq's [PrimString.cat]: [a] then [b], cut to [pstring_max_length] bytes.
// The strings are forwarded to their [operator+], which appends to an
// rvalue's buffer, so a chain of concatenations grows one string.
template <class A, class B> auto pstring_cat(A &&a, B &&b) {
  auto s = std::forward<A>(a) + std::forward<B>(b);
  if (s.size() > pstring_max_length) {
    s.resize(pstring_max_length);
  }
  return s;
}

} // namespace crane
