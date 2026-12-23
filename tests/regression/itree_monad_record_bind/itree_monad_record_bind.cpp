#include "itree_monad_record_bind.h"

template <typename CraneTcArg>
using crane_carrier_tc_1ad965ea5340ddbb = crane::fn<CraneTcArg()>;

uint64_t ItreeMonadRecordBind::t() {
  return mbind<crane_carrier_tc_1ad965ea5340ddbb, std::monostate, uint64_t>(
      io,
      []() {
        std::cout << "t";
        return std::monostate{};
      },
      [](std::monostate) {
        return mret<crane_carrier_tc_1ad965ea5340ddbb, uint64_t>(io, 2);
      })();
}
