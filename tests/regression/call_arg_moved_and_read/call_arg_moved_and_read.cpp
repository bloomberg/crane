#include "call_arg_moved_and_read.h"

CallArgMovedAndRead::client
CallArgMovedAndRead::with_stack(const CallArgMovedAndRead::client &s,
                                const List<uint64_t> &l) {
  return client{l, s.vars};
}

CallArgMovedAndRead::outcome
CallArgMovedAndRead::converts(const CallArgMovedAndRead::client &s,
                              const CallArgMovedAndRead::outcome &r) {
  auto &&_sv = r.state.vars;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return r;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(_sv.v());
    if (x == 4) {
      return outcome{s, true};
    }
    return r;
  }
}

CallArgMovedAndRead::client
CallArgMovedAndRead::settle(bool b, CallArgMovedAndRead::client s) {
  if (b) {
    return s;
  }
  return client{List<uint64_t>::nil(), List<uint64_t>::nil()};
}

CallArgMovedAndRead::outcome
CallArgMovedAndRead::keep(CallArgMovedAndRead::client s, bool b) {
  return outcome{settle(true, std::move(s)), b};
}

CallArgMovedAndRead::call
CallArgMovedAndRead::call_of(const CallArgMovedAndRead::client &s, uint64_t m) {
  auto &&_sv = s.vars;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return call::plain();
  } else {
    const auto &[_, tl] = std::get<List<uint64_t>::Cons>(_sv.v());
    return call::nested(m + 1, *tl);
  }
}

CallArgMovedAndRead::outcome
CallArgMovedAndRead::run(uint64_t depth, CallArgMovedAndRead::client s,
                         uint64_t m) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t m;
    uint64_t depth;
  };

  struct _after_run {};

  using _frame = std::variant<_call, _after_run>;
  CallArgMovedAndRead::outcome _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{m, depth});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [m, depth] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (m == UINT64_C(9)) {
        auto &&_sv = call_of(s, m);
        if (std::holds_alternative<CallArgMovedAndRead::call::Plain>(_sv.v())) {
          _result = keep(s, true);
        } else {
          const auto &[n, _] =
              std::get<CallArgMovedAndRead::call::Nested>(_sv.v());
          if (depth == 0) {
            _result = keep(s, false);
          } else {
            uint64_t d_ = depth - 1;
            _stack.emplace_back(_after_run{});
            _stack.emplace_back(_call{n, d_});
          }
        }
      } else {
        CallArgMovedAndRead::outcome r;
        CallArgMovedAndRead::client s1 =
            with_stack(s, List<uint64_t>::cons(m, s.stack));
        auto &&_sv0 = call_of(s, m);
        if (std::holds_alternative<CallArgMovedAndRead::call::Plain>(_sv0.v())) {
          r = keep(std::move(s1), true);
        } else {
          const auto &[n, _] =
              std::get<CallArgMovedAndRead::call::Nested>(_sv0.v());
          if (depth == 0) {
            r = keep(std::move(s1), false);
          } else {
            uint64_t d_ = depth - 1;
            r = converts(s1, run(d_, s1, n));
          }
        }
        _result = outcome{with_stack(r.state, s.stack), r.failed};
      }
    } else {
      _stack.pop_back();
      _result = converts(s, _result);
    }
  }
  return _result;
}
