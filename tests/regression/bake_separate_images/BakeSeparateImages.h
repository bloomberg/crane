#pragma once
/// @file
/// A later bake reads a previous image that holds a typed static block. Both
/// images must link when extracted separately from their readers.

#include <cstdint>
#include <shared_array.h>

#include "crane_bake.h"
namespace baked_data::CraneTestsRegression::bake_separate_images::BakeSeparateImages {
extern const crane::bake::image baked_answer;
}
namespace baked_data::CraneTestsRegression::bake_separate_images::BakeSeparateImages {
extern const crane::bake::image baked_table;
}

namespace BakeSeparateImages {
[[gnu::used]] inline const crane::shared_array<uint64_t> table = crane::bake::read<
    crane::shared_array<uint64_t>>(
    ::baked_data::CraneTestsRegression::bake_separate_images::BakeSeparateImages::baked_table);
uint64_t head(const crane::shared_array<uint64_t> &v);
extern const uint64_t answer;
} // namespace BakeSeparateImages
