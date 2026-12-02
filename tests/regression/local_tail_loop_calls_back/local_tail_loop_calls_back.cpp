#include "local_tail_loop_calls_back.h"

std::optional<uint64_t>
LocalTailLoopCallsBack::find(const LocalTailLoopCallsBack::tree &t,
                             uint64_t k) {
  auto scan = [&](const List<LocalTailLoopCallsBack::tree> &ts)
      -> std::optional<uint64_t> {
    // Tail recursion as a loop.
    uint64_t cur_k0 = k;
    const List<LocalTailLoopCallsBack::tree> *cur_ts = &ts;
    while (true) {
      if (std::holds_alternative<List<LocalTailLoopCallsBack::tree>::Nil>(
              cur_ts->v())) {
        return std::optional<uint64_t>();
      } else {
        const auto &[t_, ts_] =
            std::get<List<LocalTailLoopCallsBack::tree>::Cons>(cur_ts->v());
        if (cur_k0 == 0) {
          return find(t_, cur_k0);
        }
        cur_k0 = std::sub_sat(cur_k0, UINT64_C(1));
        cur_ts = ts_.get();
      }
    }
  };
  if (std::holds_alternative<LocalTailLoopCallsBack::tree::Leaf>(t.v())) {
    const auto &[n] = std::get<LocalTailLoopCallsBack::tree::Leaf>(t.v());
    return std::make_optional<uint64_t>(n);
  } else {
    const auto &[ts] = std::get<LocalTailLoopCallsBack::tree::Node>(t.v());
    return scan(*ts);
  }
}
