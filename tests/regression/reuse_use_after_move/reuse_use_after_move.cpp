#include "reuse_use_after_move.h"

uint64_t ReuseUseAfterMove::length(const ReuseUseAfterMove::mylist &l) {
  if (std::holds_alternative<ReuseUseAfterMove::mylist::Mynil>(l.v())) {
    return 0;
  }
  const auto &[_, xs] = std::get<ReuseUseAfterMove::mylist::Mycons>(l.v());
  return 1 + length(*xs);
}

uint64_t ReuseUseAfterMove::sum(const ReuseUseAfterMove::mylist &l) {
  if (std::holds_alternative<ReuseUseAfterMove::mylist::Mynil>(l.v())) {
    return 0;
  }
  const auto &[x, xs] = std::get<ReuseUseAfterMove::mylist::Mycons>(l.v());
  return x + sum(*xs);
}

ReuseUseAfterMove::mylist
ReuseUseAfterMove::rewrite_head(const ReuseUseAfterMove::mylist &l, bool b) {
  if (b) {
    if (std::holds_alternative<ReuseUseAfterMove::mylist::Mynil>(l.v())) {
      return mylist::mynil();
    }
    const auto &[_, xs] = std::get<ReuseUseAfterMove::mylist::Mycons>(l.v());
    return mylist::mycons(length(l), crane::shared_child(xs));
  } else {
    return l;
  }
}

ReuseUseAfterMove::mylist
ReuseUseAfterMove::rewrite_head_sum(const ReuseUseAfterMove::mylist &l,
                                    bool b) {
  if (b) {
    if (std::holds_alternative<ReuseUseAfterMove::mylist::Mynil>(l.v())) {
      return mylist::mynil();
    }
    const auto &[_, xs] = std::get<ReuseUseAfterMove::mylist::Mycons>(l.v());
    return mylist::mycons(sum(l), crane::shared_child(xs));
  } else {
    return l;
  }
}
