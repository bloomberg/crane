#include "tmc_nested_ctor_wrap.h"

Nat TmcNestedCtorWrap::rsize(const TmcNestedCtorWrap::rose &r) {
  const auto &[l] = std::get<TmcNestedCtorWrap::rose::Rnode>(r.v());
  return Nat::s(l->template fold_left<Nat>(
      [](const Nat &acc, const TmcNestedCtorWrap::rose &c) {
        return acc.add(rsize(c));
      },
      Nat::o()));
}

TmcNestedCtorWrap::rose TmcNestedCtorWrap::spine(const Nat &n) {
  std::size_t _pending = 0;
  const Nat *cur_n = &n;
  while (const auto *s = std::get_if<Nat::S>(&cur_n->v())) {
    const auto &[k] = *s;
    ++_pending;
    cur_n = k.get();
  }
  TmcNestedCtorWrap::rose _result =
      rose::rnode(List<TmcNestedCtorWrap::rose>::nil());
  while (_pending != 0) {
    _result = rose::rnode(List<TmcNestedCtorWrap::rose>::cons(
        std::move(_result), List<TmcNestedCtorWrap::rose>::nil()));
    --_pending;
  }
  return _result;
}
