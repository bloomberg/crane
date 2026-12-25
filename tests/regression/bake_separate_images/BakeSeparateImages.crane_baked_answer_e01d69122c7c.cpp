#include "crane_bake.h"

extern const crane::bake::image crane_baked_answer_e01d69122c7c;

// Baked by crane::bake: the value of crane_baked_answer_e01d69122c7c.
static_assert(crane::bake::data_model == 0x80408080402u,
              "crane::bake: baked on a host with other scalar widths");
constinit const std::uint64_t crane_baked_answer_e01d69122c7c_words[] = {
    0,   // no nodes
    42,  // the value: 42
};
constinit const crane::bake::image crane_baked_answer_e01d69122c7c{
    crane_baked_answer_e01d69122c7c_words, 2, nullptr, 0, nullptr, 0};
