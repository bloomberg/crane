#pragma once
/// @file
/// Compiled interfaces, the consumer: `Use` includes the header of
/// `typed_mapping_interface_lib`, written against `Narrow`, and resolves
/// `Meter` with `Narrow` too, so it is accepted.

#include <cstdint>
#include <typed_mapping_interface_lib.h>

struct Use {
  static std::uint32_t quad(std::uint32_t m);
  static inline const uint64_t answer =
      Lib::value(quad(static_cast<std::uint32_t>(UINT64_C(3))));
};
