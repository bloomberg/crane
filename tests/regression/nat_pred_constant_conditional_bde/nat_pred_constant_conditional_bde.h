#pragma once
/// @file
/// Ephyra round 40: under `Mapping.BDE.NatInt`, `Nat.pred`, `Nat.div` and
/// `Nat.modulo` tested their `unsigned int` argument as a condition,
/// <tt>n \? n - 1 : n</tt>. A constant whose argument is a conditional of
/// literals cannot bind the argument to a local, so it is written in place, and
/// clang rejected <tt>(\!(false) \? 9u : 75u) \? \.\.\.</tt> with
/// -Wtautological-constant-compare (converting the result of '?:' with integer
/// constants to a boolean always evaluates to 'true'). Fixed: the mappings
/// compare with zero, <tt>n \!= 0 \? n - 1 : n</tt>. Expected: `t = 8`,
/// `q = 50`.

#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_variant.h>
#include <bsl_vector.h>

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

struct NatPredConstantConditionalBde {
  static inline const unsigned int t = []() -> unsigned int {
    auto f = !(false) ? 9u : 75u;
    return f != 0 ? f - 1 : f;
  }();
  static inline const unsigned int q = []() -> unsigned int {
    auto f = !(false) ? 2u : 3u;
    return f != 0 ? 100u / f : 0;
  }();
};
