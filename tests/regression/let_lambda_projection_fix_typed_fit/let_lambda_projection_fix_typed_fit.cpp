#include "let_lambda_projection_fix_typed_fit.h"

bool LetLambdaProjectionFixTypedFit::z(uint64_t n) {
  crane::fn<LetLambdaProjectionFixTypedFit::pt(uint64_t)> cg = [](uint64_t) {
    return oget<LetLambdaProjectionFixTypedFit::pt>(
        []() {
          List<uint64_t> l = List<uint64_t>::nil();
          if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
            return std::optional<LetLambdaProjectionFixTypedFit::pt>();
          }
          return std::make_optional<LetLambdaProjectionFixTypedFit::pt>(
              pt{0, false});
        }(),
        pt{0, true});
  };
  return cg(n).py;
}
