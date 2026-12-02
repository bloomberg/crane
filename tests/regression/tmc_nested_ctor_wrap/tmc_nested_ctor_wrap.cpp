#include "tmc_nested_ctor_wrap.h"

Nat TmcNestedCtorWrap::rsize(const TmcNestedCtorWrap::rose &r) {
  const auto &[l] = std::get<TmcNestedCtorWrap::rose::Rnode>(r.v());
  const List<TmcNestedCtorWrap::rose> &l_value = *l;
  return Nat::s(l_value.template fold_left<Nat>(
      [](const Nat &acc, const TmcNestedCtorWrap::rose &c) {
        return acc.add(rsize(c));
      },
      Nat::o()));
}

TmcNestedCtorWrap::rose TmcNestedCtorWrap::spine(const Nat &n) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const Nat *cur_n = &n;
  while (true) {
    if (std::holds_alternative<Nat::O>(cur_n->v())) {
      TmcNestedCtorWrap::rose _result =
          rose::rnode(List<TmcNestedCtorWrap::rose>::nil());
      while (_pending != 0) {
        _result = rose::rnode(List<TmcNestedCtorWrap::rose>::cons(
            std::move(_result), List<TmcNestedCtorWrap::rose>::nil()));
        --_pending;
      }
      return _result;
    } else {
      const auto &[k] = std::get<Nat::S>(cur_n->v());
      ++_pending;
      cur_n = k.get();
    }
  }
}
