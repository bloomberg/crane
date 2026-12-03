#include "reuse_self_cycle.h"

uint64_t ReuseSelfCycle::length(const ReuseSelfCycle::mylist &l) {
  if (std::holds_alternative<ReuseSelfCycle::mylist::Mynil>(l.v())) {
    return 0;
  }
  const auto &[_, xs] = std::get<ReuseSelfCycle::mylist::Mycons>(l.v());
  return 1 + length(*xs);
}

ReuseSelfCycle::mylist
ReuseSelfCycle::prepend_self(const ReuseSelfCycle::mylist &l, bool b) {
  if (b) {
    if (std::holds_alternative<ReuseSelfCycle::mylist::Mynil>(l.v())) {
      return mylist::mynil();
    }
    const auto &[x, _] = std::get<ReuseSelfCycle::mylist::Mycons>(l.v());
    return mylist::mycons(x, l);
  } else {
    return l;
  }
}
