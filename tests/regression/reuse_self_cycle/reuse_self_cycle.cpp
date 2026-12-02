#include "reuse_self_cycle.h"

uint64_t ReuseSelfCycle::length(const ReuseSelfCycle::mylist &l) {
  if (std::holds_alternative<ReuseSelfCycle::mylist::Mycons>(l.v())) {
    const auto &[_, xs] = std::get<ReuseSelfCycle::mylist::Mycons>(l.v());
    return 1 + length(*xs);
  } else {
    return 0;
  }
}

ReuseSelfCycle::mylist
ReuseSelfCycle::prepend_self(const ReuseSelfCycle::mylist &l, bool b) {
  if (b) {
    if (std::holds_alternative<ReuseSelfCycle::mylist::Mycons>(l.v())) {
      const auto &[x, _] = std::get<ReuseSelfCycle::mylist::Mycons>(l.v());
      return mylist::mycons(x, l);
    } else {
      return mylist::mynil();
    }
  } else {
    return l;
  }
}
