#include "functor_semty_field_match_obj.h"

uint64_t
FunctorSemtyFieldMatchObj::get(FunctorSemtyFieldMatchObj::Sym,
                               const FunctorSemtyFieldMatchObj::R::result &r) {
  if (std::holds_alternative<FunctorSemtyFieldMatchObj::R::result::Rej>(r.v())) {
    return 3;
  }
  const auto &[v] =
      std::get<FunctorSemtyFieldMatchObj::R::result::Unique>(r.v());
  if (v.has_value()) {
    return 1;
  }
  return 2;
}
