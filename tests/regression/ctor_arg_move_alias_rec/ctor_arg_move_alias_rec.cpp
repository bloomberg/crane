#include "ctor_arg_move_alias_rec.h"

uint64_t CtorArgMoveAliasRec::osum(
    const CtorArgMoveAliasRec::mylist<CtorArgMoveAliasRec::inner> &o) {
  if (std::holds_alternative<
          CtorArgMoveAliasRec::mylist<CtorArgMoveAliasRec::inner>::Mynil>(o.v())) {
    return 0;
  } else {
    const auto &[h, t] = std::get<
        CtorArgMoveAliasRec::mylist<CtorArgMoveAliasRec::inner>::Mycons>(o.v());
    return h.isum() + osum(*t);
  }
}

CtorArgMoveAliasRec::mylist<CtorArgMoveAliasRec::inner>
CtorArgMoveAliasRec::annotate(
    const CtorArgMoveAliasRec::mylist<CtorArgMoveAliasRec::inner> &o) {
  if (std::holds_alternative<
          CtorArgMoveAliasRec::mylist<CtorArgMoveAliasRec::inner>::Mynil>(o.v())) {
    return o;
  } else {
    const auto &[h, t] = std::get<
        CtorArgMoveAliasRec::mylist<CtorArgMoveAliasRec::inner>::Mycons>(o.v());
    return mylist<CtorArgMoveAliasRec::inner>::mycons(
        h, mylist<CtorArgMoveAliasRec::inner>::mycons(
               inner::icons(osum(o), inner::inil()), annotate(*t)));
  }
}

uint64_t CtorArgMoveAliasRec::run(uint64_t n) {
  return osum(annotate(mylist<CtorArgMoveAliasRec::inner>::mycons(
      inner::icons(n, inner::inil()),
      mylist<CtorArgMoveAliasRec::inner>::mycons(
          inner::icons(n + 1, inner::inil()),
          mylist<CtorArgMoveAliasRec::inner>::mynil()))));
}
