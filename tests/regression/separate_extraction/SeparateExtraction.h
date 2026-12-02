#pragma once
/// @file

#include <cstdint>
#include <utility>

namespace SeparateExtraction {
uint64_t sep_add(uint64_t n, uint64_t m);
enum class Color { RED, GREEN, BLUE };
uint64_t color_to_nat(Color c);
} // namespace SeparateExtraction
