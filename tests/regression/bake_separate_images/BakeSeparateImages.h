#pragma once
/// @file
/// A later bake reads a previous image that holds a typed static block. Both
/// images must link when extracted separately from their readers.

#include <cstdint>
#include <shared_array.h>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_answer_e01d69122c7c;
extern const crane::bake::image crane_baked_table_7c5720e9282f;

namespace BakeSeparateImages {
[[gnu::used]] inline const crane::shared_array<uint64_t> table =
    crane::bake::read<crane::shared_array<uint64_t>>(
        crane_baked_table_7c5720e9282f);
uint64_t head(const crane::shared_array<uint64_t> &v);
extern const uint64_t answer;
} // namespace BakeSeparateImages
