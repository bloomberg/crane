#pragma once
/// @file
/// Crane bug: `Monads.Error.failwith` does not compile. It is the interaction
/// trees' `throw` over `exceptE`, for which Crane has no mapping, and the
/// generated code is a call with no callee:
/// `return <T2, T3, T3>(ExceptE<T1>::Throw_(e), ...)` -- "expected expression".
/// Crane ships `failwith`, and nothing exercises it.

#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

struct ErrorFailwith {
  static uint64_t safe_div(uint64_t a, uint64_t b);
  static uint64_t result();
};
