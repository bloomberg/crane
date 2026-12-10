#pragma once
/// @file
/// Crane bug, wrong result: a conditional whose condition is itself a
/// conditional, returned as an expression, is printed without parentheses
/// around the condition:
/// <tt>return b \? c : false \? std::make_optional\<uint64_t\>(3) : std::make_optional\<uint64_t\>(4);</tt>
/// C++'s `?:` groups to the right, so this is
/// <tt>b \? c : (false \? \.\. : \.\.)</tt>: for `b = c = true` it returns `c`,
/// a `bool` the `std::optional<uint64_t>` result is constructed from, `Some 1`
/// instead of `Some 3`. It compiles without a warning. Seen when the branches
/// are constructor applications (the conditional is printed as an expression);
/// with `nat` branches it is an `if` statement and right. No flags needed.
/// Found by cranefuzz (round 45, default mode, seed 45001) as a value mismatch:
/// `if (match b with true => true | false => b end) then Some None else Some None`
/// at `option (option nat)` read `Some (Some 1)`. Expected:
/// `f true true = Some 3`, `f true false = Some 4`, `f false true = Some 4`,
/// `g true = Some (Some 0)`.

#include <cstdint>
#include <memory>
#include <optional>

struct ConditionalConditionUnparenthesized {
  static std::optional<uint64_t> f(bool b, bool c);
  static std::optional<std::optional<uint64_t>> g(bool b);
};
