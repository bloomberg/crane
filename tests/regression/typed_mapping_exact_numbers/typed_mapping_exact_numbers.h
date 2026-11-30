#pragma once
/// @file
/// An exact mapping of `nat`: a test of the descriptors, not a default.
/// `ExactNat` maps `nat` to `boost::multiprecision::cpp_int`, so no value
/// wraps:
/// - `O` is `cpp_int{0}`, `S n` is `n + 1`, a match tests `n > 0` and owns
/// the predecessor `n - 1` (`OwnedProjection`);
/// - a numeral is a decimal string passed to `cpp_int`'s constructor
/// (`DecimalConstructor`), so `big`, larger than any 64-bit integer, is
/// written exactly;
/// - `cpp_int` duplicates its digits on copy (`DuplicateValue`), so a
/// read-only parameter is passed by `const cpp_int&`;
/// - <tt>Nat\.add</tt>, <tt>Nat\.mul</tt>, <tt>Nat\.ltb</tt> read their
/// arguments, and the result
/// of an arithmetic operation is converted to `cpp_int` at once, so no
/// Boost expression template outlives its operands.

#include <boost/multiprecision/cpp_int.hpp>
#include <utility>

struct TypedMappingExactNumbers {
  static boost::multiprecision::cpp_int
  factorial(const boost::multiprecision::cpp_int &n);
  /// Larger than `2^64`.
  [[gnu::used]] static inline const boost::multiprecision::cpp_int big =
      boost::multiprecision::cpp_int("100000000000000000000");
  static bool exceeds_big(const boost::multiprecision::cpp_int &n);
  static boost::multiprecision::cpp_int
  predecessor(const boost::multiprecision::cpp_int &n);
  static boost::multiprecision::cpp_int
  sum3(const boost::multiprecision::cpp_int &a,
       const boost::multiprecision::cpp_int &b,
       const boost::multiprecision::cpp_int &c);
};
