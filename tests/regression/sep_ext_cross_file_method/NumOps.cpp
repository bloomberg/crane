#include "NumOps.h"

#include "Num.h"

namespace NumOps {
bool leb(const Num::Num &a, const Num::Num &b) {
  if (std::holds_alternative<Num::Num::Zero>(a.v())) {
    return true;
  } else {
    const auto &[a_] = std::get<Num::Num::Succ>(a.v());
    if (std::holds_alternative<Num::Num::Zero>(b.v())) {
      return false;
    } else {
      const auto &[b_] = std::get<Num::Num::Succ>(b.v());
      return leb(*a_, *b_);
    }
  }
}
} // namespace NumOps
