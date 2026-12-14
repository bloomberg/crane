#include "typefix_tuple_match_obj.h"

uint64_t TypefixTupleMatchObj::first_err(uint64_t n,
                                         TypefixTupleMatchObj::tuple x) {
  if (n == 0) {
    return 0;
  }
  uint64_t k = n - 1;
  auto &&_sv = crane::any_cast<TypefixTupleMatchObj::res<crane::obj>>(
      crane::any_cast<std::pair<crane::obj, crane::obj>>(x).first);
  if (std::holds_alternative<TypefixTupleMatchObj::res<crane::obj>::ROk>(
          _sv.v())) {
    return first_err(
        k,
        crane::any_cast<std::pair<crane::obj, crane::obj>>(std::move(x))
            .second);
  } else {
    const auto &[m] =
        std::get<TypefixTupleMatchObj::res<crane::obj>::RErr>(_sv.v());
    return m;
  }
}
