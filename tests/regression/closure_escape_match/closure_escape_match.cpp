#include "closure_escape_match.h"

std::optional<crane::fn<
    ClosureEscapeMatch::mylist<uint64_t>(ClosureEscapeMatch::mylist<uint64_t>)>>
ClosureEscapeMatch::make_prepender_opt(
    const ClosureEscapeMatch::mylist<ClosureEscapeMatch::mylist<uint64_t>> &l) {
  if (std::holds_alternative<ClosureEscapeMatch::mylist<
          ClosureEscapeMatch::mylist<uint64_t>>::Mynil>(l.v())) {
    return std::optional<crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
        ClosureEscapeMatch::mylist<uint64_t>)>>();
  }
  const auto &[hd, _] = std::get<
      ClosureEscapeMatch::mylist<ClosureEscapeMatch::mylist<uint64_t>>::Mycons>(
      l.v());
  return std::make_optional<crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
      ClosureEscapeMatch::mylist<uint64_t>)>>(
      crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
          ClosureEscapeMatch::mylist<uint64_t>)>(
          [=, hd = hd](ClosureEscapeMatch::mylist<uint64_t> x) {
            return app<uint64_t>(hd, std::move(x));
          }));
}

std::optional<crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>>
ClosureEscapeMatch::make_pair_fn_opt(
    const ClosureEscapeMatch::mylist<uint64_t> &l) {
  if (std::holds_alternative<ClosureEscapeMatch::mylist<uint64_t>::Mynil>(l.v())) {
    return std::optional<
        crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>>();
  }
  const auto &[x, xs] =
      std::get<ClosureEscapeMatch::mylist<uint64_t>::Mycons>(l.v());
  const ClosureEscapeMatch::mylist<uint64_t> &xs_value = *xs;
  return std::make_optional<
      crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>>(
      crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>(
          [=, xs_value = xs_value](std::monostate) {
            return std::make_pair(x, length<uint64_t>(xs_value));
          }));
}

std::optional<crane::fn<uint64_t(uint64_t)>>
ClosureEscapeMatch::nested_closure_opt(
    const ClosureEscapeMatch::mylist<uint64_t> &a,
    const ClosureEscapeMatch::mylist<uint64_t> &b) {
  if (std::holds_alternative<ClosureEscapeMatch::mylist<uint64_t>::Mynil>(a.v())) {
    if (std::holds_alternative<ClosureEscapeMatch::mylist<uint64_t>::Mynil>(
            b.v())) {
      return std::optional<crane::fn<uint64_t(uint64_t)>>();
    } else {
      const auto &[y, _] =
          std::get<ClosureEscapeMatch::mylist<uint64_t>::Mycons>(b.v());
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([=](uint64_t n) { return y + n; }));
    }
  } else {
    const auto &[x, _] =
        std::get<ClosureEscapeMatch::mylist<uint64_t>::Mycons>(a.v());
    if (std::holds_alternative<ClosureEscapeMatch::mylist<uint64_t>::Mynil>(
            b.v())) {
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([=](uint64_t n) { return x + n; }));
    } else {
      const auto &[y, _] =
          std::get<ClosureEscapeMatch::mylist<uint64_t>::Mycons>(b.v());
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([=](uint64_t n) { return x + y + n; }));
    }
  }
}

std::pair<uint64_t, crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
                        ClosureEscapeMatch::mylist<uint64_t>)>>
ClosureEscapeMatch::closure_in_pair(
    const ClosureEscapeMatch::mylist<ClosureEscapeMatch::mylist<uint64_t>> &l) {
  if (std::holds_alternative<ClosureEscapeMatch::mylist<
          ClosureEscapeMatch::mylist<uint64_t>>::Mynil>(l.v())) {
    return std::make_pair(
        UINT64_C(0), crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
                         ClosureEscapeMatch::mylist<uint64_t>)>([](
                         ClosureEscapeMatch::mylist<uint64_t> x) {
                       return x;
                     }));
  }
  const auto &[hd, _] = std::get<
      ClosureEscapeMatch::mylist<ClosureEscapeMatch::mylist<uint64_t>>::Mycons>(
      l.v());
  return std::make_pair(length<uint64_t>(hd),
                        crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
                            ClosureEscapeMatch::mylist<uint64_t>)>([=, hd = hd](
                            ClosureEscapeMatch::mylist<uint64_t> x) {
                          return app<uint64_t>(hd, std::move(x));
                        }));
}
