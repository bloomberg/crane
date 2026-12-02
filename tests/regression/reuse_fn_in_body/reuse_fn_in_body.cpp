#include "reuse_fn_in_body.h"

uint64_t ReuseFnInBody::length(const ReuseFnInBody::mylist &l) {
  if (std::holds_alternative<ReuseFnInBody::mylist::Mycons>(l.v())) {
    const auto &[_, t] = std::get<ReuseFnInBody::mylist::Mycons>(l.v());
    return 1 + length(*t);
  } else {
    return 0;
  }
}

uint64_t ReuseFnInBody::sum(const ReuseFnInBody::mylist &l) {
  if (std::holds_alternative<ReuseFnInBody::mylist::Mycons>(l.v())) {
    const auto &[h, t] = std::get<ReuseFnInBody::mylist::Mycons>(l.v());
    return h + sum(*t);
  } else {
    return 0;
  }
}

ReuseFnInBody::mylist ReuseFnInBody::prefix_sum(const ReuseFnInBody::mylist &l,
                                                bool b) {
  if (b) {
    if (std::holds_alternative<ReuseFnInBody::mylist::Mycons>(l.v())) {
      const auto &[h, t] = std::get<ReuseFnInBody::mylist::Mycons>(l.v());
      return mylist::mycons(sum(l) + h, crane::shared_child(t));
    } else {
      return mylist::mynil();
    }
  } else {
    return l;
  }
}
