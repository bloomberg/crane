#include "inlined_match_saved_moved.h"

InlinedMatchSavedMoved::engine
InlinedMatchSavedMoved::with_stack(const InlinedMatchSavedMoved::engine &st,
                                   const List<uint64_t> &s) {
  return engine{st.rows, auth{st.cat.owner, s}};
}

std::optional<uint64_t>
InlinedMatchSavedMoved::definer(const InlinedMatchSavedMoved::engine &st,
                                uint64_t n) {
  if (n == st.cat.owner) {
    return std::optional<uint64_t>();
  }
  return std::make_optional<uint64_t>(n + 100);
}

InlinedMatchSavedMoved::stmt
InlinedMatchSavedMoved::body(uint64_t n,
                             const InlinedMatchSavedMoved::engine &st) {
  auto &&_sv = st.rows;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return stmt::snone();
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(_sv.v());
    return x < n ? stmt::sother(n) : stmt::scall(n + 1, st.rows);
  }
}

InlinedMatchSavedMoved::engine
InlinedMatchSavedMoved::settle(bool b, InlinedMatchSavedMoved::engine st) {
  if (b) {
    return st;
  }
  return engine{List<uint64_t>::nil(), std::move(st).cat};
}

InlinedMatchSavedMoved::outcome
InlinedMatchSavedMoved::other(InlinedMatchSavedMoved::engine st, uint64_t n) {
  return outcome{settle(true, std::move(st)),
                 List<uint64_t>::cons(n, List<uint64_t>::nil())};
}

InlinedMatchSavedMoved::outcome
InlinedMatchSavedMoved::also(const List<uint64_t> &ks,
                             InlinedMatchSavedMoved::outcome r) {
  if (std::holds_alternative<List<uint64_t>::Nil>(ks.v())) {
    return r;
  }
  return outcome{r.state, ks.app(r.lines)};
}

InlinedMatchSavedMoved::outcome
InlinedMatchSavedMoved::simple(InlinedMatchSavedMoved::engine st,
                               const InlinedMatchSavedMoved::stmt &p) {
  if (std::holds_alternative<InlinedMatchSavedMoved::stmt::SOther>(p.v())) {
    const auto &[m] = std::get<InlinedMatchSavedMoved::stmt::SOther>(p.v());
    return other(std::move(st), m);
  } else {
    return other(std::move(st), 0);
  }
}

InlinedMatchSavedMoved::outcome
InlinedMatchSavedMoved::run(uint64_t depth, InlinedMatchSavedMoved::engine st,
                            uint64_t n) {
  auto &&_sv = body(n, st);
  if (std::holds_alternative<InlinedMatchSavedMoved::stmt::SCall>(_sv.v())) {
    const auto &[n0, l] =
        std::get<InlinedMatchSavedMoved::stmt::SCall>(_sv.v());
    InlinedMatchSavedMoved::stmt p = stmt::scall(n0, l);
    std::optional<uint64_t> d = definer(st, n);
    InlinedMatchSavedMoved::outcome _tmp1;
    if (d.has_value()) {
      const uint64_t &u = *d;
      List<uint64_t> old = st.cat.stack;
      if (std::holds_alternative<InlinedMatchSavedMoved::stmt::SCall>(p.v())) {
        const auto &[m, _] =
            std::get<InlinedMatchSavedMoved::stmt::SCall>(p.v());
        InlinedMatchSavedMoved::outcome r;
        if (depth == 0) {
          r = other(with_stack(st, List<uint64_t>::cons(u, old)), 7);
        } else {
          uint64_t d_ = depth - 1;
          r = run(d_, with_stack(st, List<uint64_t>::cons(u, old)), m);
        }
        _tmp1 = outcome{with_stack(r.state, old), r.lines};
      } else {
        InlinedMatchSavedMoved::outcome r =
            simple(with_stack(st, List<uint64_t>::cons(u, old)), p);
        _tmp1 = outcome{with_stack(r.state, old), r.lines};
      }
    } else {
      if (std::holds_alternative<InlinedMatchSavedMoved::stmt::SCall>(p.v())) {
        const auto &[m, _] =
            std::get<InlinedMatchSavedMoved::stmt::SCall>(p.v());
        if (depth == 0) {
          _tmp1 = other(st, 7);
        } else {
          uint64_t d_ = depth - 1;
          _tmp1 = run(d_, st, m);
        }
      } else {
        _tmp1 = simple(st, p);
      }
    }
    return also(std::move(st).rows, std::move(_tmp1));
  } else if (
          std::holds_alternative<InlinedMatchSavedMoved::stmt::SOther>(_sv.v())) {
    const auto &[n0] = std::get<InlinedMatchSavedMoved::stmt::SOther>(_sv.v());
    InlinedMatchSavedMoved::stmt p = stmt::sother(n0);
    std::optional<uint64_t> d = definer(st, n);
    InlinedMatchSavedMoved::outcome _tmp2;
    if (d.has_value()) {
      const uint64_t &u = *d;
      List<uint64_t> old = st.cat.stack;
      if (std::holds_alternative<InlinedMatchSavedMoved::stmt::SCall>(p.v())) {
        const auto &[m, _] =
            std::get<InlinedMatchSavedMoved::stmt::SCall>(p.v());
        InlinedMatchSavedMoved::outcome r;
        if (depth == 0) {
          r = other(with_stack(st, List<uint64_t>::cons(u, old)), 7);
        } else {
          uint64_t d_ = depth - 1;
          r = run(d_, with_stack(st, List<uint64_t>::cons(u, old)), m);
        }
        _tmp2 = outcome{with_stack(r.state, old), r.lines};
      } else {
        InlinedMatchSavedMoved::outcome r =
            simple(with_stack(st, List<uint64_t>::cons(u, old)), p);
        _tmp2 = outcome{with_stack(r.state, old), r.lines};
      }
    } else {
      if (std::holds_alternative<InlinedMatchSavedMoved::stmt::SCall>(p.v())) {
        const auto &[m, _] =
            std::get<InlinedMatchSavedMoved::stmt::SCall>(p.v());
        if (depth == 0) {
          _tmp2 = other(st, 7);
        } else {
          uint64_t d_ = depth - 1;
          _tmp2 = run(d_, st, m);
        }
      } else {
        _tmp2 = simple(st, p);
      }
    }
    return also(std::move(st).rows, std::move(_tmp2));
  } else {
    return other(std::move(st), 0);
  }
}
