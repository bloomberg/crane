#include "typefix_curried_none_arg.h"

TypefixCurriedNoneArg::opts
TypefixCurriedNoneArg::restart(std::optional<uint64_t> n,
                               const TypefixCurriedNoneArg::opts &o) {
  return opts{n, o.step};
}
