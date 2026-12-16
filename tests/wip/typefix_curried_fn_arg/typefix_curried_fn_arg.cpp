#include "typefix_curried_fn_arg.h"

TypefixCurriedFnArg::value
TypefixCurriedFnArg::unsem(TypefixCurriedFnArg::Nt,
                           const TypefixCurriedFnArg::sem &s) {
  const auto &[v] = s;
  return v;
}

TypefixCurriedFnArg::entry TypefixCurriedFnArg::rule(
    TypefixCurriedFnArg::Nt x, List<TypefixCurriedFnArg::Nt> ys,
    TypefixCurriedFnArg::curried<TypefixCurriedFnArg::value> f) {
  return SigT<std::pair<TypefixCurriedFnArg::Nt, List<TypefixCurriedFnArg::Nt>>,
              crane::fn<TypefixCurriedFnArg::sem(crane::obj)>>::existt(
      std::make_pair(x, ys),
      crane::fn<TypefixCurriedFnArg::sem(crane::obj)>([=, f = std::move(f)](
          const crane::obj &_any_vs) -> TypefixCurriedFnArg::sem {
        TypefixCurriedFnArg::sem vs =
            crane::any_cast<TypefixCurriedFnArg::sem>(_any_vs);
        return sem::sem0(uncurry<TypefixCurriedFnArg::value>(ys, f, vs));
      }));
}

TypefixCurriedFnArg::sem
TypefixCurriedFnArg::run(const TypefixCurriedFnArg::entry &p,
                         TypefixCurriedFnArg::vals x) {
  return p.projT2()(std::move(x));
}
