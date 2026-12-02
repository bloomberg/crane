#pragma once
/// @file

#include <cstdint>

struct IdentifierEscapeParam {
  static uint64_t id_from_param(uint64_t double_);
  static uint64_t add_one_from_param(uint64_t double_);
  static inline const uint64_t t = add_one_from_param(6);
};
