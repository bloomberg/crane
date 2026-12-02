#include "accum_closure_escape.h"

AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>>
AccumClosureEscape::build_adders(
    const AccumClosureEscape::mylist<uint64_t> &l,
    AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  if (std::holds_alternative<AccumClosureEscape::mylist<uint64_t>::Mynil>(l.v())) {
    return acc;
  } else {
    const auto &[h, t] =
        std::get<AccumClosureEscape::mylist<uint64_t>::Mycons>(l.v());
    const AccumClosureEscape::mylist<uint64_t> &t_value = *t;
    return build_adders(t_value, mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                                     [=](uint64_t x) { return h + x; },
                                     std::move(acc)));
  }
}

uint64_t AccumClosureEscape::apply_first(
    const AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t x) {
  if (std::holds_alternative<
          AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
          fns.v())) {
    return 0;
  } else {
    const auto &[f, _] = std::get<
        AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
        fns.v());
    return f(x);
  }
}

uint64_t AccumClosureEscape::apply_all_sum(
    const AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t x) {
  if (std::holds_alternative<
          AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
          fns.v())) {
    return 0;
  } else {
    const auto &[f, rest] = std::get<
        AccumClosureEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
        fns.v());
    return f(x) + apply_all_sum(*rest, x);
  }
}

uint64_t AccumClosureEscape::compose_from_list(
    const AccumClosureEscape::mylist<uint64_t> &l,
    const crane::fn<uint64_t(uint64_t)> &acc, uint64_t x) {
  if (std::holds_alternative<AccumClosureEscape::mylist<uint64_t>::Mynil>(l.v())) {
    return acc(x);
  } else {
    const auto &[h, t] =
        std::get<AccumClosureEscape::mylist<uint64_t>::Mycons>(l.v());
    const AccumClosureEscape::mylist<uint64_t> &t_value = *t;
    return compose_from_list(
        t_value,
        [=, acc = acc](uint64_t x0) { return acc(h + x0); },
        x);
  }
}
