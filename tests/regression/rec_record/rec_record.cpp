#include "rec_record.h"

uint64_t RecRecord::rlist_sum(const RecRecord::rlist<uint64_t> &l) {
  if (std::holds_alternative<RecRecord::rlist<uint64_t>::Rnil>(l.v())) {
    return 0;
  } else {
    const auto &[x, rest] = std::get<RecRecord::rlist<uint64_t>::Rcons>(l.v());
    return x + rlist_sum(*rest);
  }
}
