#include "erased_type_field_lambda.h"

uint64_t ErasedTypeFieldLambda::weigh(const ErasedTypeFieldLambda::slot &s) {
  return s.pairs.template fold_left<uint64_t>(
      [](uint64_t a,
         const std::pair<ErasedTypeFieldLambda::sty,
                         crane::fn<uint64_t(ErasedTypeFieldLambda::sty)>> &p) {
        return a + p.second(p.first);
      },
      UINT64_C(0));
}
