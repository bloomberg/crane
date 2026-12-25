#include "BakeSeparateImages.h"

namespace BakeSeparateImages {
uint64_t head(const crane::shared_array<uint64_t> &v) {
  if (v.empty()) {
    return 0;
  }
  const uint64_t &x = v.front();
  return x;
}

const uint64_t answer = crane::bake::read<uint64_t>(
    ::baked_data::CraneTestsRegression::bake_separate_images::BakeSeparateImages::baked_answer);
} // namespace BakeSeparateImages
