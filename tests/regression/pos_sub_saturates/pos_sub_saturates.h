#pragma once
/// @file

/// Every definitions and early properties about positive numbers
/// are placed in a module `Pos` for qualification purpose.
struct Pos {};

/// `positive` has no zero: Rocq's <tt>Pos\.sub x y</tt> is 1 when `x <= y`, and
/// <tt>Pos\.pred 1</tt> is 1.  Mapping.NInt printed both as plain unsigned
/// subtraction, so <tt>Pos\.sub 2 5</tt> wrapped around and <tt>Pos\.pred
/// 1</tt> was 0.
struct PosSubSaturates {
  static unsigned int s(unsigned int x0_, unsigned int x1_);
  static unsigned int p(unsigned int x0_);
  static inline const unsigned int t = (2u > 5u ? 2u - 5u : 1u);
};
