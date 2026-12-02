#include "match_ref_after_move.h"

MatchRefAfterMove::mypair<uint64_t, uint64_t>
MatchRefAfterMove::head_and_tail_length(
    const MatchRefAfterMove::mylist<uint64_t> &l) {
  if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(l.v())) {
    return mypair<uint64_t, uint64_t>::mkpair(UINT64_C(0), UINT64_C(0));
  } else {
    const auto &[h, t] =
        std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
    return mypair<uint64_t, uint64_t>::mkpair(h, t->mylist_length());
  }
}

uint64_t MatchRefAfterMove::nested_match_probe(
    const MatchRefAfterMove::mylist<uint64_t> &l) {
  if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(l.v())) {
    return 0;
  } else {
    const auto &[h, t] =
        std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
    auto &&_sv0 = *t;
    if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(
            _sv0.v())) {
      return h;
    } else {
      const auto &[h2, t2] =
          std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(_sv0.v());
      return h + h2 + t2->mylist_length();
    }
  }
}

MatchRefAfterMove::mypair<uint64_t, MatchRefAfterMove::mylist<uint64_t>>
MatchRefAfterMove::match_into_pair(const MatchRefAfterMove::mylist<uint64_t> &l) {
  if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(l.v())) {
    return mypair<uint64_t, MatchRefAfterMove::mylist<uint64_t>>::mkpair(
        UINT64_C(0), mylist<uint64_t>::mynil());
  } else {
    const auto &[h, t] =
        std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
    return mypair<uint64_t, MatchRefAfterMove::mylist<uint64_t>>::mkpair(
        h, mylist<uint64_t>::mycons(h + 1, crane::shared_child(t)));
  }
}

MatchRefAfterMove::mypair<uint64_t, MatchRefAfterMove::mylist<uint64_t>>
MatchRefAfterMove::double_match(const MatchRefAfterMove::mylist<uint64_t> &l) {
  uint64_t h = [&]() {
    if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(
            l.v())) {
      return UINT64_C(0);
    } else {
      const auto &[h0, _] =
          std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
      return h0;
    }
  }();
  MatchRefAfterMove::mylist<uint64_t> t = [&]() {
    if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(
            l.v())) {
      return mylist<uint64_t>::mynil();
    } else {
      const auto &[_, t0] =
          std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
      return *t0;
    }
  }();
  return mypair<uint64_t, MatchRefAfterMove::mylist<uint64_t>>::mkpair(
      h, std::move(t));
}

uint64_t
MatchRefAfterMove::mylist_sum(const MatchRefAfterMove::mylist<uint64_t> &l) {
  if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(l.v())) {
    return 0;
  } else {
    const auto &[h, t] =
        std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
    return h + mylist_sum(*t);
  }
}

uint64_t MatchRefAfterMove::complex_match(
    const MatchRefAfterMove::either<MatchRefAfterMove::mylist<uint64_t>,
                                    MatchRefAfterMove::mylist<uint64_t>> &e) {
  if (std::holds_alternative<
          MatchRefAfterMove::either<MatchRefAfterMove::mylist<uint64_t>,
                                    MatchRefAfterMove::mylist<uint64_t>>::Left>(
          e.v())) {
    const auto &[l] = std::get<
        MatchRefAfterMove::either<MatchRefAfterMove::mylist<uint64_t>,
                                  MatchRefAfterMove::mylist<uint64_t>>::Left>(
        e.v());
    if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(
            l.v())) {
      return 0;
    } else {
      const auto &[h, _] =
          std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
      return h;
    }
  } else {
    const auto &[l] = std::get<
        MatchRefAfterMove::either<MatchRefAfterMove::mylist<uint64_t>,
                                  MatchRefAfterMove::mylist<uint64_t>>::Right>(
        e.v());
    if (std::holds_alternative<MatchRefAfterMove::mylist<uint64_t>::Mynil>(
            l.v())) {
      return 999;
    } else {
      const auto &[h, t] =
          std::get<MatchRefAfterMove::mylist<uint64_t>::Mycons>(l.v());
      return h + t->mylist_length();
    }
  }
}
