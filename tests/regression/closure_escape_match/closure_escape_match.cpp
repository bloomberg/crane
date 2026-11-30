#include "closure_escape_match.h"

std::optional<crane::fn<
    ClosureEscapeMatch::mylist<uint64_t>(ClosureEscapeMatch::mylist<uint64_t>)>>
ClosureEscapeMatch::make_prepender_opt(
    const ClosureEscapeMatch::mylist<ClosureEscapeMatch::mylist<uint64_t>> &l) {
  if (std::holds_alternative<typename ClosureEscapeMatch::mylist<
          ClosureEscapeMatch::mylist<uint64_t>>::Mynil>(l.v())) {
    return std::optional<crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
        ClosureEscapeMatch::mylist<uint64_t>)>>();
  } else {
    const auto &[a0, _] = std::get<typename ClosureEscapeMatch::mylist<
        ClosureEscapeMatch::mylist<uint64_t>>::Mycons>(l.v());
    return std::make_optional<crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
        ClosureEscapeMatch::mylist<uint64_t>)>>(
        crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
            ClosureEscapeMatch::mylist<uint64_t>)>(
            [=, a0 = a0](ClosureEscapeMatch::mylist<uint64_t> x) {
              return app<uint64_t>(a0, std::move(x));
            }));
  }
}

std::optional<crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>>
ClosureEscapeMatch::make_pair_fn_opt(
    const ClosureEscapeMatch::mylist<uint64_t> &l) {
  if (std::holds_alternative<
          typename ClosureEscapeMatch::mylist<uint64_t>::Mynil>(l.v())) {
    return std::optional<
        crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>>();
  } else {
    const auto &[a0, a1] =
        std::get<typename ClosureEscapeMatch::mylist<uint64_t>::Mycons>(l.v());
    const ClosureEscapeMatch::mylist<uint64_t> &a1_value = *a1;
    return std::make_optional<
        crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>>(
        crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>(
            [=, a1_value = a1_value](std::monostate) {
              return std::make_pair(a0, length<uint64_t>(a1_value));
            }));
  }
}

std::optional<crane::fn<uint64_t(uint64_t)>>
ClosureEscapeMatch::nested_closure_opt(
    const ClosureEscapeMatch::mylist<uint64_t> &a,
    const ClosureEscapeMatch::mylist<uint64_t> &b) {
  if (std::holds_alternative<
          typename ClosureEscapeMatch::mylist<uint64_t>::Mynil>(a.v())) {
    if (std::holds_alternative<
            typename ClosureEscapeMatch::mylist<uint64_t>::Mynil>(b.v())) {
      return std::optional<crane::fn<uint64_t(uint64_t)>>();
    } else {
      const auto &[a00, _] = std::get<
          typename ClosureEscapeMatch::mylist<uint64_t>::Mycons>(b.v());
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([=](uint64_t n) { return a00 + n; }));
    }
  } else {
    const auto &[a0, _] =
        std::get<typename ClosureEscapeMatch::mylist<uint64_t>::Mycons>(a.v());
    if (std::holds_alternative<
            typename ClosureEscapeMatch::mylist<uint64_t>::Mynil>(b.v())) {
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([=](uint64_t n) { return a0 + n; }));
    } else {
      const auto &[a00, _] = std::get<
          typename ClosureEscapeMatch::mylist<uint64_t>::Mycons>(b.v());
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>(
              [=](uint64_t n) { return a0 + a00 + n; }));
    }
  }
}

std::pair<uint64_t, crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
                        ClosureEscapeMatch::mylist<uint64_t>)>>
ClosureEscapeMatch::closure_in_pair(
    const ClosureEscapeMatch::mylist<ClosureEscapeMatch::mylist<uint64_t>> &l) {
  if (std::holds_alternative<typename ClosureEscapeMatch::mylist<
          ClosureEscapeMatch::mylist<uint64_t>>::Mynil>(l.v())) {
    return std::make_pair(
        UINT64_C(0), crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
                         ClosureEscapeMatch::mylist<uint64_t>)>([](
                         ClosureEscapeMatch::mylist<uint64_t> x) {
                       return x;
                     }));
  } else {
    const auto &[a0, _] = std::get<typename ClosureEscapeMatch::mylist<
        ClosureEscapeMatch::mylist<uint64_t>>::Mycons>(l.v());
    return std::make_pair(
        length<uint64_t>(a0),
        crane::fn<ClosureEscapeMatch::mylist<uint64_t>(
            ClosureEscapeMatch::mylist<uint64_t>)>(
            [=, a0 = a0](ClosureEscapeMatch::mylist<uint64_t> x) {
              return app<uint64_t>(a0, std::move(x));
            }));
  }
}
