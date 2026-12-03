#pragma once
/// @file

#include <cstdint>

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// `@nil A` in a polymorphic definition prints as `List<crane::obj>::nil()`
/// instead of `List<T1>::nil()`, so `fold_left`'s `requires` clause rejects the
/// step function (`const crane::obj &` is not a `T1`). The same erasure shows
/// as "no viable conversion from 'List\<crane::obj\>'" when a local fixpoint's
/// accumulator is a literal list of `@nil A`; `g` is that list without the
/// fixpoint.
///
/// Nothing but the parameter written at `nil` says what the list holds; it
/// names one of the definition's own type variables, which the constructor now
/// takes when unification leaves its type argument open.
struct PolyNilTypeErased {
  template <typename A> static A f(A a) { return a; }

  static inline const uint64_t t = f<uint64_t>(4);

  template <typename A> static uint64_t g(const A &) { return 2; }

  static inline const uint64_t u = g<bool>(true);
};
