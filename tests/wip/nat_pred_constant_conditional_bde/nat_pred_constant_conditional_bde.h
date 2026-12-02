#pragma once
/// @file
/// Crane bug (Ephyra round 40, pre-existing): under
/// <tt>Mapping\.NatIntBDE</tt>,
/// <tt>Nat\.pred</tt>, <tt>Nat\.div</tt> and <tt>Nat\.modulo</tt> test their
/// `unsigned int`
/// argument as a condition, <tt>n \? n - 1 : n</tt>. A constant whose argument
/// is a
/// conditional of literals cannot bind the argument to a local, so it is
/// written in place.  Expected: `t = 8`, `q = 50`.  Actual: clang rejects
/// <tt>(\!(false) \? 9u : 75u) \? \.\.\.</tt> with
/// -Wtautological-constant-compare
/// (converting the result of '?:' with integer constants to a boolean
/// always evaluates to 'true').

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
  static inline const unsigned int t =
      ((!(false) ? 9u : 75u) ? (!(false) ? 9u : 75u) - 1
                             : (!(false) ? 9u : 75u));
  static inline const unsigned int q =
      ((!(false) ? 2u : 3u) ? 100u / (!(false) ? 2u : 3u) : 0);
};
