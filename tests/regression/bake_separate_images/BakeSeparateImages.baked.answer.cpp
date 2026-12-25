// Baked Rocq constant: CraneTestsRegression.bake_separate_images.BakeSeparateImages.answer
// Crane generated this file. Re-run Crane Bake to change the data.

// The reader reconstructs the value from the 64-bit word stream.
// When present, text chunks hold string bytes and static blocks
// hold arrays that the reader can use directly.
// The descriptor at the end gives the pointer and count for each
// section, in this order: words, static blocks, text chunks.

#include "crane_bake.h"

// Export the descriptor for the generated code that reads this image.
namespace baked_data::CraneTestsRegression::bake_separate_images::BakeSeparateImages { extern const crane::bake::image baked_answer; }

// Baked by crane::bake: the value of crane_baked_answer_e01d69122c7c.
static_assert(crane::bake::data_model == 0x80408080402u,
              "crane::bake: baked on a host with other scalar widths");
constinit const std::uint64_t crane_baked_answer_e01d69122c7c_words[] = {
    0,   // no nodes
    42,  // the value: 42
};

namespace baked_data::CraneTestsRegression::bake_separate_images::BakeSeparateImages {
constinit const crane::bake::image baked_answer{
    crane_baked_answer_e01d69122c7c_words, 2, nullptr, 0, nullptr, 0};
} // namespace baked_data::CraneTestsRegression::bake_separate_images::BakeSeparateImages
