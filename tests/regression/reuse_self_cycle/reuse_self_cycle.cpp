#include "reuse_self_cycle.h"

uint64_t ReuseSelfCycle::length(const ReuseSelfCycle::mylist &l) {
  if (std::holds_alternative<typename ReuseSelfCycle::mylist::Mycons>(l.v())) {
    const auto &[_, a1] =
        std::get<typename ReuseSelfCycle::mylist::Mycons>(l.v());
    return 1 + length(*a1);
  } else {
    return 0;
  }
}

ReuseSelfCycle::mylist
ReuseSelfCycle::prepend_self(const ReuseSelfCycle::mylist &l, bool b) {
  if (b) {
    if (std::holds_alternative<typename ReuseSelfCycle::mylist::Mycons>(l.v())) {
      const auto &[a0, _] =
          std::get<typename ReuseSelfCycle::mylist::Mycons>(l.v());
      return mylist::mycons(a0, l);
    } else {
      return mylist::mynil();
    }
  } else {
    return l;
  }
}
