#include "mutual_tmc_loopify.h"

MutualTmcLoopify::mylist MutualTmcLoopify::evens(const Nat &n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const Nat *n;
  };

  struct _call_odds_entry {
    const Nat *n0;
  };

  struct _after_odds_entry {
    Nat n;
  };

  struct _after_evens {
    Nat n0;
  };

  using _frame =
      std::variant<_call, _call_odds_entry, _after_odds_entry, _after_evens>;
  MutualTmcLoopify::mylist _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const Nat &n = *std::get<_call>(_popped).n;
      _stack.pop_back();
      if (std::holds_alternative<Nat::O>(n.v())) {
        _result = mylist::mnil();
      } else {
        const auto &[k] = std::get<Nat::S>(n.v());
        _stack.emplace_back(_after_odds_entry{n});
        _stack.emplace_back(_call_odds_entry{k.get()});
      }
    } else if (std::holds_alternative<_call_odds_entry>(_popped)) {
      const Nat &n0 = *std::get<_call_odds_entry>(_popped).n0;
      _stack.pop_back();
      if (std::holds_alternative<Nat::O>(n0.v())) {
        _result = mylist::mnil();
      } else {
        const auto &[k] = std::get<Nat::S>(n0.v());
        _stack.emplace_back(_after_evens{n0});
        _stack.emplace_back(_call{k.get()});
      }
    } else if (std::holds_alternative<_after_odds_entry>(_popped)) {
      auto [n] = std::move(std::get<_after_odds_entry>(_popped));
      _stack.pop_back();
      _result = mylist::mcons(std::move(n), std::move(_result));
    } else {
      auto [n0] = std::move(std::get<_after_evens>(_popped));
      _stack.pop_back();
      _result = mylist::mcons(std::move(n0), std::move(_result));
    }
  }
  return _result;
}

MutualTmcLoopify::mylist MutualTmcLoopify::odds(const Nat &n) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return mylist::mnil();
  }
  const auto &[k] = std::get<Nat::S>(n.v());
  return mylist::mcons(n, evens(*k));
}

Nat MutualTmcLoopify::len(const MutualTmcLoopify::mylist &l) {
  if (std::holds_alternative<MutualTmcLoopify::mylist::Mnil>(l.v())) {
    return Nat::o();
  }
  const auto &[_, r] = std::get<MutualTmcLoopify::mylist::Mcons>(l.v());
  return Nat::s(len(*r));
}
