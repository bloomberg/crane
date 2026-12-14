#include "functor_semty_field_match_obj.h"

uint64_t
FunctorSemtyFieldMatchObj::get(FunctorSemtyFieldMatchObj::Sym,
                               const FunctorSemtyFieldMatchObj::R::result &r) {
  if (std::holds_alternative<FunctorSemtyFieldMatchObj::R::result::Rej>(r.v())) {
    return 3;
  }
  const auto &[v] =
      std::get<FunctorSemtyFieldMatchObj::R::result::Unique>(r.v());
  auto _cs = crane::any_cast<std::optional<crane::obj>>(v);
  if (_cs.has_value()) {
    return 1;
  }
  return 2;
}

uint64_t
FunctorSemtyFieldMatchObj::getA(const FunctorSemtyFieldMatchObj::R::result &r) {
  if (std::holds_alternative<FunctorSemtyFieldMatchObj::R::result::Rej>(r.v())) {
    return 5;
  }
  const auto &[v] =
      std::get<FunctorSemtyFieldMatchObj::R::result::Unique>(r.v());
  auto _cs = crane::any_cast<std::optional<crane::obj>>(v);
  if (_cs.has_value()) {
    const auto &n = *_cs;
    return crane::any_cast<uint64_t>(n);
  }
  return 0;
}

uint64_t FunctorSemtyFieldMatchObj::getT(
    FunctorSemtyFieldMatchObj::Sym,
    const FunctorSemtyFieldMatchObj::R::tagged<uint64_t> &r) {
  if (std::holds_alternative<
          FunctorSemtyFieldMatchObj::R::tagged<uint64_t>::Untag>(r.v())) {
    return 9;
  }
  const auto &[a, v] =
      std::get<FunctorSemtyFieldMatchObj::R::tagged<uint64_t>::Tag>(r.v());
  auto _cs = crane::any_cast<std::optional<crane::obj>>(v);
  if (_cs.has_value()) {
    return a;
  }
  return a + 1;
}

uint64_t FunctorSemtyFieldMatchObj::getR(
    FunctorSemtyFieldMatchObj::Sym,
    const FunctorSemtyFieldMatchObj::R2::result &r) {
  if (std::holds_alternative<FunctorSemtyFieldMatchObj::R2::result::Rej>(r.v())) {
    return 3;
  }
  const auto &[v] =
      std::get<FunctorSemtyFieldMatchObj::R2::result::Unique>(r.v());
  auto &&_sv = crane::any_cast<FunctorSemtyFieldMatchObj::res<crane::obj>>(v);
  if (std::holds_alternative<FunctorSemtyFieldMatchObj::res<crane::obj>::Res0>(
          _sv.v())) {
    return 1;
  } else {
    return 2;
  }
}
