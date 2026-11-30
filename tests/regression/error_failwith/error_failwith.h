#pragma once

#include <crane_itree.h>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

struct Nat {};

struct ErrorFailwith {
  static uint64_t safe_div(uint64_t a, uint64_t b);
  static uint64_t result();
};
