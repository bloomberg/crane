#include "reuse_use_after_move.h"

uint64_t ReuseUseAfterMove::length(const ReuseUseAfterMove::mylist &l) {
  if (std::holds_alternative<typename ReuseUseAfterMove::mylist::Mycons>(l.v())) {
    const auto &[_, a1] =
        std::get<typename ReuseUseAfterMove::mylist::Mycons>(l.v());
    return 1 + length(*a1);
  } else {
    return 0;
  }
}

uint64_t ReuseUseAfterMove::sum(const ReuseUseAfterMove::mylist &l) {
  if (std::holds_alternative<typename ReuseUseAfterMove::mylist::Mycons>(l.v())) {
    const auto &[a0, a1] =
        std::get<typename ReuseUseAfterMove::mylist::Mycons>(l.v());
    return a0 + sum(*a1);
  } else {
    return 0;
  }
}

ReuseUseAfterMove::mylist
ReuseUseAfterMove::rewrite_head(const ReuseUseAfterMove::mylist &l, bool b) {
  if (b) {
    if (std::holds_alternative<typename ReuseUseAfterMove::mylist::Mycons>(
            l.v())) {
      const auto &[_, a1] =
          std::get<typename ReuseUseAfterMove::mylist::Mycons>(l.v());
      return mylist::mycons(length(l), crane::shared_child(a1));
    } else {
      return mylist::mynil();
    }
  } else {
    return l;
  }
}

ReuseUseAfterMove::mylist
ReuseUseAfterMove::rewrite_head_sum(const ReuseUseAfterMove::mylist &l,
                                    bool b) {
  if (b) {
    if (std::holds_alternative<typename ReuseUseAfterMove::mylist::Mycons>(
            l.v())) {
      const auto &[_, a1] =
          std::get<typename ReuseUseAfterMove::mylist::Mycons>(l.v());
      return mylist::mycons(sum(l), crane::shared_child(a1));
    } else {
      return mylist::mynil();
    }
  } else {
    return l;
  }
}
