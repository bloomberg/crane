#include "loopify_cps_consumer.h"

std::optional<uint64_t>
LoopifyCpsConsumer::go(const LoopifyCpsConsumer::query &q,
                       const LoopifyCpsConsumer::consumer &k, uint64_t b) {
  LoopifyCpsConsumer::consumer cur_k = k;
  const LoopifyCpsConsumer::query *cur_q = &q;
  while (true) {
    if (std::holds_alternative<LoopifyCpsConsumer::query::Leaf>(cur_q->v())) {
      const auto &[n] = std::get<LoopifyCpsConsumer::query::Leaf>(cur_q->v());
      return cur_k(n, b);
    } else if (
            std::holds_alternative<LoopifyCpsConsumer::query::Prod>(cur_q->v())) {
      const auto &[q1, q2] =
          std::get<LoopifyCpsConsumer::query::Prod>(cur_q->v());
      const LoopifyCpsConsumer::query &q2_value = *q2;
      cur_k = [=, q2_value = q2_value](uint64_t a, uint64_t b1) {
        return go(
            q2_value,
            [=, cur_k = cur_k](uint64_t c, uint64_t b2) {
              return cur_k(a + c, b2);
            },
            b1);
      };
      cur_q = q1.get();
    } else {
      const auto &[q1] = std::get<LoopifyCpsConsumer::query::Even>(cur_q->v());
      cur_k = [=](uint64_t a, uint64_t b1) -> std::optional<uint64_t> {
        return Nat::even(a) ? cur_k(a, b1) : std::make_optional<uint64_t>(b1);
      };
      cur_q = q1.get();
    }
  }
}

bool Nat::even(uint64_t n) {
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return false;
    }
    uint64_t n_ = n0 - 1;
    n = n_;
  }
  return true;
}
