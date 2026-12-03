#pragma once
/// @file
/// Typed mappings with an abstract interface, and the diagnostics of using a
/// mapped type the way its mapping forbids.
///
/// - `Counter`: an axiomatised type mapped to `std::int64_t` with
/// `AbstractInterface`, used only through operation mappings.
/// - `Token`: an inductive mapped abstractly. Matching on it, or building it,
/// in source is refused.
/// - `Bead`: given a legacy `Crane Extract Numeral` and a typed mapping, which
/// is refused.

#include <cstdint>

struct TypedMappingAbstract {
  static std::int64_t ticks(uint64_t n, std::int64_t c);
  static uint64_t count_to(uint64_t n);
  static std::int64_t later(std::int64_t c);
};
