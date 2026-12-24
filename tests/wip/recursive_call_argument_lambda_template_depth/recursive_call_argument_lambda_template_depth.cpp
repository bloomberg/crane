#include "recursive_call_argument_lambda_template_depth.h"

uint64_t RecursiveCallArgumentLambdaTemplateDepth::sum(
    const RecursiveCallArgumentLambdaTemplateDepth::tree &t0) {
  if (std::holds_alternative<
          RecursiveCallArgumentLambdaTemplateDepth::tree::Leaf>(t0.v())) {
    const auto &[n] =
        std::get<RecursiveCallArgumentLambdaTemplateDepth::tree::Leaf>(t0.v());
    return n;
  } else {
    const auto &[a, b] =
        std::get<RecursiveCallArgumentLambdaTemplateDepth::tree::Node>(t0.v());
    return sum(*a) + sum(*b);
  }
}
