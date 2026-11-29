#include "id_fn_result_unboxed.h"

IdFnResultUnboxed::stream IdFnResultUnboxed::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename IdFnResultUnboxed::stream::SCons {
        return {n, sconst(n)};
      });
}

uint64_t IdFnResultUnboxed::len(const List<uint64_t> &x0_) {
  return x0_.length();
}

List<uint64_t> IdFnResultUnboxed::dup(uint64_t n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto id_1 =
      crane::immortal(
          Datatypes::template id<crane::fn<List<uint64_t>(uint64_t)>>(
              [](uint64_t k) {
                return List<uint64_t>::cons(
                    k, List<uint64_t>::cons(k, List<uint64_t>::nil()));
              }));
  return id_1(n);
}

uint64_t IdFnResultUnboxed::head_or_7(uint64_t n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto id_1 =
      crane::immortal(
          Datatypes::template id<crane::fn<List<uint64_t>(uint64_t)>>(
              [](uint64_t k) {
                return List<uint64_t>::cons(k, List<uint64_t>::nil());
              }));
  auto &&_sv = id_1(n);
  if (std::holds_alternative<typename List<uint64_t>::Nil>(_sv.v())) {
    return UINT64_C(7);
  } else {
    const auto &[a0, _] = std::get<typename List<uint64_t>::Cons>(_sv.v());
    return a0;
  }
}
