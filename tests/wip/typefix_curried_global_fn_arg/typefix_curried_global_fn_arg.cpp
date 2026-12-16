#include "typefix_curried_global_fn_arg.h"

TypefixCurriedGlobalFnArg::value
TypefixCurriedGlobalFnArg::unsem(TypefixCurriedGlobalFnArg::Nt,
                                 const TypefixCurriedGlobalFnArg::sem &s) {
  const auto &[v] = s;
  return v;
}

TypefixCurriedGlobalFnArg::entry TypefixCurriedGlobalFnArg::rule(
    TypefixCurriedGlobalFnArg::Nt x, List<TypefixCurriedGlobalFnArg::Nt> ys,
    TypefixCurriedGlobalFnArg::curried<TypefixCurriedGlobalFnArg::value> f) {
  return SigT<std::pair<TypefixCurriedGlobalFnArg::Nt,
                        List<TypefixCurriedGlobalFnArg::Nt>>,
              crane::fn<TypefixCurriedGlobalFnArg::sem(crane::obj)>>::existt(
      std::make_pair(x, ys),
      crane::fn<TypefixCurriedGlobalFnArg::sem(crane::obj)>([=,
                                                             f = std::move(f)](
          const crane::obj &vs) -> TypefixCurriedGlobalFnArg::sem {
        return sem::sem0(uncurry<TypefixCurriedGlobalFnArg::value>(ys, f, vs));
      }));
}

TypefixCurriedGlobalFnArg::sem
TypefixCurriedGlobalFnArg::run(const TypefixCurriedGlobalFnArg::entry &p,
                               TypefixCurriedGlobalFnArg::vals x) {
  return p.projT2()(std::move(x));
}

uint64_t TypefixCurriedGlobalFnArg::succ1(uint64_t n) { return n + 1; }
