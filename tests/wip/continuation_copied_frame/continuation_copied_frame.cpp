#include "continuation_copied_frame.h"

ContinuationCopiedFrame::client
ContinuationCopiedFrame::with_stack(const ContinuationCopiedFrame::client &s,
                                    const List<uint64_t> &l) {
  return client{l, s.vars, s.f0, s.f1, s.f2, s.f3, s.f4, s.f5, s.f6, s.f7, s.f8,
                s.f9, s.f10, s.f11, s.f12, s.f13, s.f14, s.f15, s.f16, s.f17,
                s.f18, s.f19, s.f20, s.f21, s.f22, s.f23};
}

ContinuationCopiedFrame::client
ContinuationCopiedFrame::with_vars(const ContinuationCopiedFrame::client &s,
                                   const List<uint64_t> &l) {
  return client{s.stack, l, s.f0, s.f1, s.f2, s.f3, s.f4, s.f5, s.f6, s.f7,
                s.f8, s.f9, s.f10, s.f11, s.f12, s.f13, s.f14, s.f15, s.f16,
                s.f17, s.f18, s.f19, s.f20, s.f21, s.f22, s.f23};
}

ContinuationCopiedFrame::outcome
ContinuationCopiedFrame::converts(const ContinuationCopiedFrame::outcome &r) {
  auto &&_sv = r.state.vars;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return r;
  } else {
    const auto &[x, tl] = std::get<List<uint64_t>::Cons>(_sv.v());
    return outcome{
        with_vars(r.state, List<uint64_t>::cons(x, crane::shared_child(tl))),
        r.failed};
  }
}

ContinuationCopiedFrame::call
ContinuationCopiedFrame::call_of(const ContinuationCopiedFrame::client &s,
                                 uint64_t m) {
  auto &&_sv = s.vars;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return call::plain();
  } else {
    const auto &[_, tl] = std::get<List<uint64_t>::Cons>(_sv.v());
    return call::nested(m + 1, *tl);
  }
}

ContinuationCopiedFrame::outcome
ContinuationCopiedFrame::plain(const ContinuationCopiedFrame::client &s,
                               uint64_t m) {
  return outcome{with_vars(s, List<uint64_t>::cons(m, List<uint64_t>::nil())),
                 false};
}

ContinuationCopiedFrame::outcome ContinuationCopiedFrame::run(
    uint64_t depth, const ContinuationCopiedFrame::client &s, uint64_t m) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t m;
    ContinuationCopiedFrame::client s;
    uint64_t depth;
  };

  struct _after_run {};

  struct _after_run_in_S {
    List<uint64_t> old;
  };

  using _frame = std::variant<_call, _after_run, _after_run_in_S>;
  ContinuationCopiedFrame::outcome _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{m, s, depth});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [m, s, depth] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      auto &&_sv = s.vars;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        _result = outcome{std::move(s), true};
      } else {
        const auto &[x, _] = std::get<List<uint64_t>::Cons>(_sv.v());
        uint64_t m_;
        if (x == 77) {
          m_ = x;
        } else {
          m_ = m;
        }
        if (88 < m_) {
          ContinuationCopiedFrame::outcome r;
          ContinuationCopiedFrame::client s0 =
              with_vars(s, List<uint64_t>::cons(m_, s.vars));
          if (m_ == 99) {
            auto &&_sv0 = call_of(s0, m_);
            if (std::holds_alternative<ContinuationCopiedFrame::call::Plain>(
                    _sv0.v())) {
              r = plain(s0, m_);
            } else {
              const auto &[u, _] =
                  std::get<ContinuationCopiedFrame::call::Nested>(_sv0.v());
              if (depth == 0) {
                r = plain(s0, u);
              } else {
                uint64_t d_ = depth - 1;
                r = converts(run(d_, s0, u));
              }
            }
          } else {
            const List<uint64_t> &old = s0.stack;
            auto &&_sv1 = call_of(s0, m_);
            if (std::holds_alternative<ContinuationCopiedFrame::call::Plain>(
                    _sv1.v())) {
              ContinuationCopiedFrame::outcome r0 =
                  plain(with_stack(s0, List<uint64_t>::cons(m_, old)), m_);
              r = outcome{with_stack(r0.state, old), r0.failed};
            } else {
              const auto &[u, _] =
                  std::get<ContinuationCopiedFrame::call::Nested>(_sv1.v());
              ContinuationCopiedFrame::outcome r0;
              if (depth == 0) {
                r0 = plain(with_stack(s0, List<uint64_t>::cons(m_, old)), u);
              } else {
                uint64_t d_ = depth - 1;
                r0 = converts(
                    run(d_, with_stack(s0, List<uint64_t>::cons(m_, old)), u));
              }
              r = outcome{with_stack(r0.state, old), r0.failed};
            }
          }
          _result = outcome{with_vars(r.state, std::move(s).vars), r.failed};
        } else if (m_ == 99) {
          auto &&_sv2 = call_of(s, m_);
          if (std::holds_alternative<ContinuationCopiedFrame::call::Plain>(
                  _sv2.v())) {
            _result = plain(s, m_);
          } else {
            const auto &[u, _] =
                std::get<ContinuationCopiedFrame::call::Nested>(_sv2.v());
            if (depth == 0) {
              _result = plain(s, u);
            } else {
              uint64_t d_ = depth - 1;
              _stack.emplace_back(_after_run{});
              _stack.emplace_back(_call{u, std::move(s), d_});
            }
          }
        } else {
          const List<uint64_t> &old = s.stack;
          auto &&_sv3 = call_of(s, m_);
          if (std::holds_alternative<ContinuationCopiedFrame::call::Plain>(
                  _sv3.v())) {
            ContinuationCopiedFrame::outcome r =
                plain(with_stack(s, List<uint64_t>::cons(m_, old)), m_);
            _result = outcome{with_stack(r.state, old), r.failed};
          } else {
            const auto &[u, _] =
                std::get<ContinuationCopiedFrame::call::Nested>(_sv3.v());
            ContinuationCopiedFrame::outcome r;
            if (depth == 0) {
              r = plain(with_stack(s, List<uint64_t>::cons(m_, old)), u);
              _result = outcome{with_stack(r.state, old), r.failed};
            } else {
              uint64_t d_ = depth - 1;
              _stack.emplace_back(_after_run_in_S{old});
              _stack.emplace_back(
                  _call{u, with_stack(s, List<uint64_t>::cons(m_, old)), d_});
            }
          }
        }
      }
    } else if (std::holds_alternative<_after_run>(_popped)) {
      _stack.pop_back();
      _result = converts(_result);
    } else {
      auto [old] = std::move(std::get<_after_run_in_S>(_popped));
      _stack.pop_back();
      ContinuationCopiedFrame::outcome r = converts(_result);
      _result = outcome{with_stack(r.state, old), r.failed};
    }
  }
  return _result;
}

uint64_t ContinuationCopiedFrame::t(uint64_t n) {
  return run(n, start, 100).state.vars.template fold_right<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      UINT64_C(0));
}
