#pragma once
/// @file
/// A condition a mapping writes with an operator, `a < b`, is negated in
/// parentheses, `!(a < b)`: the branch of the `if` that does nothing is not
/// written, and the other stands under the negated test. Found by cranefuzz
/// (FZ_EFFX, FZ_GMP). Expected: `t 0 3` prints "ne", `t 3 3` prints "ge",
/// `t 7 9` prints "nex"; each answers 1.

#include <gmpxx.h>
#include <iostream>

struct NegatedConditionGmp {
  static mpz_class t(const mpz_class &a, const mpz_class &b);
};
