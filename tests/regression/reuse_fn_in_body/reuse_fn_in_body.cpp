#include "reuse_fn_in_body.h"

uint64_t ReuseFnInBody::length(const ReuseFnInBody::mylist &l) {
  if (std::holds_alternative<ReuseFnInBody::mylist::Mynil>(l.v())) {
    return 0;
  }
  const auto &[_, t] = std::get<ReuseFnInBody::mylist::Mycons>(l.v());
  return 1 + length(*t);
}

uint64_t ReuseFnInBody::sum(const ReuseFnInBody::mylist &l) {
  if (std::holds_alternative<ReuseFnInBody::mylist::Mynil>(l.v())) {
    return 0;
  }
  const auto &[h, t] = std::get<ReuseFnInBody::mylist::Mycons>(l.v());
  return h + sum(*t);
}

ReuseFnInBody::mylist ReuseFnInBody::prefix_sum(const ReuseFnInBody::mylist &l,
                                                bool b) {
  if (b) {
    if (std::holds_alternative<ReuseFnInBody::mylist::Mynil>(l.v())) {
      return mylist::mynil();
    }
    const auto &[h, t] = std::get<ReuseFnInBody::mylist::Mycons>(l.v());
    return mylist::mycons(sum(l) + h, crane::shared_child(t));
  } else {
    return l;
  }
}
