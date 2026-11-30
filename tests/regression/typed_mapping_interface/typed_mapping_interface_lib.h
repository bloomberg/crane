#pragma once
/// @file
/// Compiled interfaces (src/base/mapping_interface.mli), the library
/// half: Meter has two incompatible typed mappings, `Narrow`
/// (`std::uint32_t`) and `Wide` (`std::uint64_t`).  `Lib` is extracted on
/// its own into <tt>typed_mapping_interface_lib\.{h,cpp}</tt> with `Narrow`
/// imported, and the unit records that it was written against `Narrow`.
/// <tt>Use\.v</tt> includes that header with `Narrow` imported too;
/// <tt>Mismatch\.v</tt> resolves Meter differently and is refused.

#include <cstdint>

struct Lib {
  static std::uint32_t double_(std::uint32_t m);
  static uint64_t value(std::uint32_t m);
};
