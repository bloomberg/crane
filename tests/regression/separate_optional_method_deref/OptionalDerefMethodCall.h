#pragma once
/// @file
/// Regression: `low` is a method of `d`, defined in another file
/// (OptionalDerefTy.v) under Separate Extraction. A match on an option whose
/// Some branch wraps the method call in a constructor and whose None branch is
/// a call becomes a ternary; the call's receiver, the dereferenced optional,
/// must be parenthesised since member access binds tighter than unary star.
/// Expected: `f = Some 3`.

#include <cstdint>
#include <memory>
#include <optional>

#include "OptionalDerefTy.h"

namespace OptionalDerefMethodCall {
std::optional<OptionalDerefTy::D> pick(uint64_t n);
std::optional<uint64_t> pick2(uint64_t n);
std::optional<uint64_t> g(uint64_t n);
const std::optional<uint64_t> f = g(3);
} // namespace OptionalDerefMethodCall
