#include "result_bind_tail.h"

ResultBindTail::result<std::pair<uint64_t, uint64_t>>
ResultBindTail::row_of(uint64_t n) {
  if (n == 0) {
    return result<std::pair<uint64_t, uint64_t>>::err(0);
  }
  uint64_t k = n - 1;
  return result<std::pair<uint64_t, uint64_t>>::ok(std::make_pair(n, k));
}

ResultBindTail::result<uint64_t> ResultBindTail::checked(uint64_t n) {
  if (n == 0) {
    return result<uint64_t>::err(1);
  }
  uint64_t k = n - 1;
  return result<uint64_t>::ok(k);
}

ResultBindTail::result<std::pair<List<uint64_t>, List<uint64_t>>>
ResultBindTail::rows_bind(const List<uint64_t> &rows, const List<uint64_t> &as_,
                          const List<uint64_t> &bs) {
  List<uint64_t> cur_bs = bs;
  List<uint64_t> cur_as_ = as_;
  const List<uint64_t> *cur_rows = &rows;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_rows->v())) {
    const auto &[n, rest] = *c;
    auto &&_sv0 = row_of(n);
    if (std::holds_alternative<
            ResultBindTail::result<std::pair<uint64_t, uint64_t>>::Err>(
            _sv0.v())) {
      const auto &[e] =
          std::get<ResultBindTail::result<std::pair<uint64_t, uint64_t>>::Err>(
              _sv0.v());
      return result<std::pair<List<uint64_t>, List<uint64_t>>>::err(e);
    } else {
      const auto &[a] =
          std::get<ResultBindTail::result<std::pair<uint64_t, uint64_t>>::Ok>(
              _sv0.v());
      const auto &[a0, b] = a;
      auto &&_sv1 = checked(a0);
      if (std::holds_alternative<ResultBindTail::result<uint64_t>::Err>(
              _sv1.v())) {
        const auto &[e] =
            std::get<ResultBindTail::result<uint64_t>::Err>(_sv1.v());
        return result<std::pair<List<uint64_t>, List<uint64_t>>>::err(e);
      } else {
        const auto &[a1] =
            std::get<ResultBindTail::result<uint64_t>::Ok>(_sv1.v());
        cur_bs = List<uint64_t>::cons(b, std::move(cur_bs));
        cur_as_ = List<uint64_t>::cons(a1, std::move(cur_as_));
        cur_rows = rest.get();
      }
    }
  }
  return result<std::pair<List<uint64_t>, List<uint64_t>>>::ok(
      std::make_pair(cur_as_.rev_append(List<uint64_t>::nil()),
                     cur_bs.rev_append(List<uint64_t>::nil())));
}

ResultBindTail::result<uint64_t>
ResultBindTail::sum_bind(const List<uint64_t> &rows, uint64_t acc) {
  const List<uint64_t> *cur_rows = &rows;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_rows->v())) {
    const auto &[n, rest] = *c;
    auto &&_sv0 = row_of(n);
    if (std::holds_alternative<
            ResultBindTail::result<std::pair<uint64_t, uint64_t>>::Err>(
            _sv0.v())) {
      const auto &[e] =
          std::get<ResultBindTail::result<std::pair<uint64_t, uint64_t>>::Err>(
              _sv0.v());
      return result<uint64_t>::err(e);
    } else {
      const auto &[a] =
          std::get<ResultBindTail::result<std::pair<uint64_t, uint64_t>>::Ok>(
              _sv0.v());
      const auto &[a0, b] = a;
      auto &&_sv1 = checked(a0);
      if (std::holds_alternative<ResultBindTail::result<uint64_t>::Err>(
              _sv1.v())) {
        const auto &[e] =
            std::get<ResultBindTail::result<uint64_t>::Err>(_sv1.v());
        return result<uint64_t>::err(e);
      } else {
        const auto &[a1] =
            std::get<ResultBindTail::result<uint64_t>::Ok>(_sv1.v());
        auto &&_sv2 = checked(b + 1);
        if (std::holds_alternative<ResultBindTail::result<uint64_t>::Err>(
                _sv2.v())) {
          const auto &[e] =
              std::get<ResultBindTail::result<uint64_t>::Err>(_sv2.v());
          return result<uint64_t>::err(e);
        } else {
          const auto &[a2] =
              std::get<ResultBindTail::result<uint64_t>::Ok>(_sv2.v());
          auto &&_sv3 = checked(crane::saturating_sub(a1, a2) + 1);
          if (std::holds_alternative<ResultBindTail::result<uint64_t>::Err>(
                  _sv3.v())) {
            const auto &[e] =
                std::get<ResultBindTail::result<uint64_t>::Err>(_sv3.v());
            return result<uint64_t>::err(e);
          } else {
            const auto &[a3] =
                std::get<ResultBindTail::result<uint64_t>::Ok>(_sv3.v());
            acc = crane::saturating_sub(acc + a3 + a0, b);
            cur_rows = rest.get();
          }
        }
      }
    }
  }
  return result<uint64_t>::ok(acc);
}

uint64_t ResultBindTail::firsts(
    const ResultBindTail::result<std::pair<List<uint64_t>,
                                           List<uint64_t>>> &r) {
  if (std::holds_alternative<ResultBindTail::result<
          std::pair<List<uint64_t>, List<uint64_t>>>::Err>(r.v())) {
    const auto &[e] = std::get<
        ResultBindTail::result<std::pair<List<uint64_t>, List<uint64_t>>>::Err>(
        r.v());
    return e;
  } else {
    const auto &[p] = std::get<
        ResultBindTail::result<std::pair<List<uint64_t>, List<uint64_t>>>::Ok>(
        r.v());
    const auto &[a, b] = p;
    return a.length() + b.length();
  }
}

uint64_t ResultBindTail::value(const ResultBindTail::result<uint64_t> &r) {
  if (std::holds_alternative<ResultBindTail::result<uint64_t>::Ok>(r.v())) {
    const auto &[n] = std::get<ResultBindTail::result<uint64_t>::Ok>(r.v());
    return n;
  } else {
    const auto &[e] = std::get<ResultBindTail::result<uint64_t>::Err>(r.v());
    return 100 + e;
  }
}

uint64_t ResultBindTail::rows_run(uint64_t n, uint64_t x) {
  return firsts(
      rows_bind(ListDef::repeat<uint64_t>(3, n)
                    .app(List<uint64_t>::cons(x, List<uint64_t>::nil())),
                List<uint64_t>::nil(), List<uint64_t>::nil()));
}

uint64_t ResultBindTail::sum_run(uint64_t n, uint64_t x) {
  return value(
      sum_bind(ListDef::repeat<uint64_t>(3, n)
                   .app(List<uint64_t>::cons(x, List<uint64_t>::nil())),
               0));
}
