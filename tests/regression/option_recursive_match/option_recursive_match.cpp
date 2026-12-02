#include "option_recursive_match.h"

Nat OptionRecursiveMatch::len(const OptionRecursiveMatch::chain &c) {
  const auto &[_, o] = std::get<OptionRecursiveMatch::chain::C>(c.v());
  auto &&_sv0 = *o;
  if (std::holds_alternative<Option<OptionRecursiveMatch::chain>::Some>(
          _sv0.v())) {
    const auto &[r] =
        std::get<Option<OptionRecursiveMatch::chain>::Some>(_sv0.v());
    return Nat::s(len(r));
  } else {
    return Nat::s(Nat::o());
  }
}
