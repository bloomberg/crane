#include "ctor_arg_move_alias.h"

uint64_t CtorArgMoveAlias::osum(
    const CtorArgMoveAlias::mylist<CtorArgMoveAlias::inner> &o) {
  if (std::holds_alternative<
          CtorArgMoveAlias::mylist<CtorArgMoveAlias::inner>::Mynil>(o.v())) {
    return 0;
  } else {
    const auto &[h, t] =
        std::get<CtorArgMoveAlias::mylist<CtorArgMoveAlias::inner>::Mycons>(
            o.v());
    return h.isum() + osum(*t);
  }
}

CtorArgMoveAlias::pack CtorArgMoveAlias::grab(
    const CtorArgMoveAlias::mylist<CtorArgMoveAlias::inner> &o) {
  if (std::holds_alternative<
          CtorArgMoveAlias::mylist<CtorArgMoveAlias::inner>::Mynil>(o.v())) {
    return pack::plist(o);
  } else {
    const auto &[h, _] =
        std::get<CtorArgMoveAlias::mylist<CtorArgMoveAlias::inner>::Mycons>(
            o.v());
    return pack::pack0(h, osum(o));
  }
}

uint64_t CtorArgMoveAlias::run(uint64_t n) {
  auto &&_sv = grab(mylist<CtorArgMoveAlias::inner>::mycons(
      inner::icons(n, inner::icons(n + 1, inner::inil())),
      mylist<CtorArgMoveAlias::inner>::mynil()));
  if (std::holds_alternative<CtorArgMoveAlias::pack::Pack0>(_sv.v())) {
    const auto &[i, s] = std::get<CtorArgMoveAlias::pack::Pack0>(_sv.v());
    return s + i.isum();
  } else {
    const auto &[l] = std::get<CtorArgMoveAlias::pack::PList>(_sv.v());
    return osum(l);
  }
}
