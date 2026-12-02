#include "reuse_alias.h"

ReuseAlias::mylist<uint64_t>
ReuseAlias::inc_head(const ReuseAlias::mylist<uint64_t> &l) {
  if (std::holds_alternative<ReuseAlias::mylist<uint64_t>::Mynil>(l.v())) {
    return mylist<uint64_t>::mynil();
  } else {
    const auto &[x, xs] = std::get<ReuseAlias::mylist<uint64_t>::Mycons>(l.v());
    return mylist<uint64_t>::mycons(x + 1, crane::shared_child(xs));
  }
}

std::pair<ReuseAlias::mylist<uint64_t>, ReuseAlias::mylist<uint64_t>>
ReuseAlias::double_use(const ReuseAlias::mylist<uint64_t> &l) {
  return std::make_pair(inc_head(l), l);
}

std::pair<uint64_t, uint64_t>
ReuseAlias::double_call(const ReuseAlias::mylist<uint64_t> &l) {
  return std::make_pair(length<uint64_t>(l), length<uint64_t>(inc_head(l)));
}

std::pair<ReuseAlias::mylist<uint64_t>, uint64_t>
ReuseAlias::alias_and_match(const ReuseAlias::mylist<uint64_t> &l) {
  if (std::holds_alternative<ReuseAlias::mylist<uint64_t>::Mynil>(l.v())) {
    return std::make_pair(l, UINT64_C(0));
  } else {
    const auto &[x, _] = std::get<ReuseAlias::mylist<uint64_t>::Mycons>(l.v());
    return std::make_pair(l, x);
  }
}

std::pair<ReuseAlias::mylist<uint64_t>, ReuseAlias::mylist<uint64_t>>
ReuseAlias::scrutinee_in_branch(const ReuseAlias::mylist<uint64_t> &l) {
  if (std::holds_alternative<ReuseAlias::mylist<uint64_t>::Mynil>(l.v())) {
    return std::make_pair(mylist<uint64_t>::mynil(), mylist<uint64_t>::mynil());
  } else {
    const auto &[_, xs] = std::get<ReuseAlias::mylist<uint64_t>::Mycons>(l.v());
    return std::make_pair(l, *xs);
  }
}

ReuseAlias::mylist<uint64_t>
ReuseAlias::triple_inc(const ReuseAlias::mylist<uint64_t> &l) {
  return inc_head(inc_head(inc_head(l)));
}
