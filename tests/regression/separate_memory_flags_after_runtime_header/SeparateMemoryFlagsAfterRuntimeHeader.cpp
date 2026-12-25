#include "SeparateMemoryFlagsAfterRuntimeHeader.h"
#include <crane_fn.h>

#include "BinNums.h"
#include "BinPos.h"

namespace SeparateMemoryFlagsAfterRuntimeHeader {
uint64_t SeparateMemoryFlagsAfterRuntimeHeader::t() {
  uint64_t _x = crane::rec<uint64_t, uint64_t>(
      [](uint64_t k) -> uint64_t {
        if (k == 0) {
          return 1;
        }
        uint64_t k0 = k - 1;
        return crane::rec_call<uint64_t, uint64_t>(k0);
      },
      UINT64_C(1));
  auto &&_sv = BinPos::Pos::of_nat(UINT64_C(10));
  if (crane::holds_alternative<BinNums::Positive::XI>(_sv.v())) {
    return 3;
  } else if (crane::holds_alternative<BinNums::Positive::XO>(_sv.v())) {
    return 2;
  } else {
    return 1;
  }
}
} // namespace SeparateMemoryFlagsAfterRuntimeHeader
