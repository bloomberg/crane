#pragma once
/// @file

/// Every definitions and early properties about positive numbers
/// are placed in a module `N` for qualification purpose.
struct N {};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// Wrong value, no diagnostic.  Rocq defines <tt>N\.modulo x 0 = x</tt>, but
/// Mapping.NInt prints <tt>N\.modulo</tt> as <tt>(\%a1 == 0u \? 0u : \%a0 \%
/// \%a1)</tt>, so
/// <tt>N\.modulo 4 0</tt> is `0` in C++. NIntBDE and NGMP have the same zero
/// branch;
/// <tt>N\.div x 0 = 0</tt> is right.  Not a fixed-width effect.
struct NModuloByZero {
  static unsigned int a(unsigned int x0_, unsigned int x1_);
  static constexpr unsigned int t = 4;
};
