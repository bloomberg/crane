#include "option_recursive_match.h"

Nat OptionRecursiveMatch::len(const OptionRecursiveMatch::chain &c) {
  const auto &[_, o] = std::get<OptionRecursiveMatch::chain::C>(c.v());
  if (std::holds_alternative<Option<OptionRecursiveMatch::chain>::None>(o->v())) {
    return Nat::s(Nat::o());
  }
  const auto &[r] = std::get<Option<OptionRecursiveMatch::chain>::Some>(o->v());
  return Nat::s(len(r));
}
