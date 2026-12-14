#include "typefix_curried_none_obj.h"

TypefixCurriedNoneObj::expr TypefixCurriedNoneObj::apply2(
    const List<TypefixCurriedNoneObj::Sym> &ys,
    TypefixCurriedNoneObj::curried<TypefixCurriedNoneObj::expr> r) {
  if (std::holds_alternative<List<TypefixCurriedNoneObj::Sym>::Nil>(ys.v())) {
    return crane::any_cast<TypefixCurriedNoneObj::expr>(std::move(r));
  }
  const auto &[s, ys_] =
      std::get<List<TypefixCurriedNoneObj::Sym>::Cons>(ys.v());
  switch (s) {
  case Sym::A: {
    return apply2(*ys_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                            std::move(r))(UINT64_C(1)));
  }
  case Sym::B: {
    return apply2(*ys_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                            std::move(r))(expr::lit(2)));
  }
  default:
    std::unreachable();
  }
}

uint64_t TypefixCurriedNoneObj::size(const TypefixCurriedNoneObj::expr &e) {
  if (std::holds_alternative<TypefixCurriedNoneObj::expr::Lit>(e.v())) {
    const auto &[n] = std::get<TypefixCurriedNoneObj::expr::Lit>(e.v());
    return n;
  } else {
    const auto &[c, _] = std::get<TypefixCurriedNoneObj::expr::Trim>(e.v());
    if ((*c).has_value()) {
      return 20;
    }
    return 10;
  }
}
