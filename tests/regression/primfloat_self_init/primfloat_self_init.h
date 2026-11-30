#pragma once
/// @file
/// <tt>Mapping\.Std</tt> maps <tt>PrimFloat\.float</tt> to `double` but leaves
/// the primitive
/// constants of that type unmapped, so each one extracts to a C++ constant
/// initialised from itself:
///
/// static inline const double infinity = infinity;
///
/// which reads its own storage before it is initialised.  The program compiles
/// and runs, and `infinity` and `nan` silently hold zero instead of the values
/// they name.

struct PrimFloat {
  static inline const double infinity = __builtin_inf();
  static inline const double nan = __builtin_nan("");
};

struct PrimFloatSelfInit {
  static inline const double inf = PrimFloat::infinity;
  static inline const double not_a_number = PrimFloat::nan;
  static inline const double ordinary = 0x1p-1;
};
