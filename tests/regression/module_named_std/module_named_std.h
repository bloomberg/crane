#pragma once
/// @file

#include <cstdint>

struct ModuleNamedStd {
  struct std_ {
    static constexpr uint64_t x = 1;
  };

  static inline const uint64_t go = std_::x;
};
