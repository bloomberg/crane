#include "BinPos.h"

#include "BinNums.h"

namespace BinPos {
BinNums::Positive Pos::succ(const BinNums::Positive &x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_2 =
      crane::immortal(BinNums::Positive::xo(BinNums::Positive::xh()));
  if (crane::holds_alternative<BinNums::Positive::XI>(x.v())) {
    const auto &[p] = crane::get<BinNums::Positive::XI>(x.v());
    return BinNums::Positive::xo(succ(*p));
  } else if (crane::holds_alternative<BinNums::Positive::XO>(x.v())) {
    const auto &[p] = crane::get<BinNums::Positive::XO>(x.v());
    return BinNums::Positive::xi(*p);
  } else {
    return pos_2;
  }
}

BinNums::Positive Pos::of_nat(uint64_t n) {
  if (n == 0) {
    return BinNums::Positive::xh();
  }
  uint64_t x = n - 1;
  return x == 0 ? BinNums::Positive::xh() : succ(of_nat(x));
}
} // namespace BinPos
