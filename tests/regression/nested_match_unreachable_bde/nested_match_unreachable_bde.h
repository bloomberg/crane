#pragma once
/// @file
/// Found by the BDE probe after Ephyra round 20. A match on two values of
/// an enum-like inductive (`comparison`) under <tt>Mapping\.BDE</tt>.
///
/// Expected: compiles with the BDE flavour (C++20); the program prints
/// `1 0 1`.
///
/// Fixed: the outer `switch` ended in `default: std::unreachable();`, which
/// C++23 added: "no member named 'unreachable' in namespace 'std'" under
/// the BDE build's `-std=c++20`.  The BDE flavour now writes
/// `crane::unreachable()` (obj.h), the builtin where the
/// standard library lacks `std::unreachable`.

#include "obj.h"
#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <utility>

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

enum class Comparison;
enum class Comparison { e_EQ, e_LT, e_GT };

struct NestedMatchUnreachableBde {
  static bool same(Comparison c, Comparison d);
  static inline const bool t1 = same(Comparison::e_LT, Comparison::e_LT);
  static inline const bool t2 = same(Comparison::e_LT, Comparison::e_GT);
  static inline const bool t3 = same(Comparison::e_GT, Comparison::e_GT);
};
