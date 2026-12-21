#pragma once
/// @file

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// Wrong value, no diagnostic. Rocq defines `N.modulo x 0 = x`, but
/// Mapping.Std.NInt prints `N.modulo` as
/// <tt>(\%a1 == 0u \? 0u : \%a0 \% \%a1)</tt>, so `N.modulo 4 0` is `0` in C++.
/// NIntBDE and NGMP have the same zero branch; `N.div x 0 = 0` is right. Not a
/// fixed-width effect.
struct NModuloByZero {
  static unsigned int a(unsigned int a0, unsigned int b);
  static constexpr unsigned int t = 4;
};
