#include "typefix_curried_none_branch.h"

std::optional<uint64_t> TypefixCurriedNoneBranch::check(bool b, uint64_t n) {
  if (b) {
    return std::optional<uint64_t>();
  }
  return std::make_optional<uint64_t>(n);
}
