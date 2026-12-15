#include "typefix_curried_none_call.h"

TypefixCurriedNoneCall::opts
TypefixCurriedNoneCall::restart(std::optional<uint64_t> n,
                                const TypefixCurriedNoneCall::opts &o) {
  return opts{n, o.step};
}

TypefixCurriedNoneCall::entry TypefixCurriedNoneCall::rule_entry(
    TypefixCurriedNoneCall::Nt x, const List<TypefixCurriedNoneCall::sym> &ys,
    TypefixCurriedNoneCall::curried<TypefixCurriedNoneCall::value> f) {
  return SigT<
      TypefixCurriedNoneCall::Nt,
      SigT<List<TypefixCurriedNoneCall::sym>,
           TypefixCurriedNoneCall::curried<TypefixCurriedNoneCall::value>>>::existt(
      x,
      SigT<List<TypefixCurriedNoneCall::sym>,
           TypefixCurriedNoneCall::curried<TypefixCurriedNoneCall::value>>::existt(
          ys, std::move(f)));
}
