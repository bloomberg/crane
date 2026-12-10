#pragma once
/// @file
/// Regression: a conditional whose condition is itself a conditional, returned
/// as an expression, was printed without parentheses around the condition,
/// <tt>return b \? c : false \? A : B</tt>, which C++ groups as
/// <tt>b \? c : (false \? A : B)</tt>: `f true true` returned `Some 1` (the
/// `bool` `c` converted) instead of `Some 3`. The condition reached the printer
/// as a mapping's text `%scrut` (bool's case test), whose hole was taken as
/// delimited because nothing surrounds it. A hole at the edge of a mapping's
/// text is now delimited only where the text itself is (an argument, an
/// initialiser, a returned value, a statement), so the inner conditional is
/// parenthesised. Found by cranefuzz (round 45, default mode, seed 45001).
/// Expected: `f true true = Some 3`, `f true false = Some 4`,
/// `f false true = Some 4`, `g true = Some (Some 0)`.

#include <cstdint>
#include <memory>
#include <optional>

struct ConditionalConditionUnparenthesized {
  static std::optional<uint64_t> f(bool b, bool c);
  static std::optional<std::optional<uint64_t>> g(bool b);
};
