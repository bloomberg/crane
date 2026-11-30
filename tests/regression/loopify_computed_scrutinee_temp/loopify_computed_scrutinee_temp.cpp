#include "loopify_computed_scrutinee_temp.h"

uint64_t
LoopifyComputedScrutineeTemp::hd(const LoopifyComputedScrutineeTemp::lst &l) {
  if (std::holds_alternative<typename LoopifyComputedScrutineeTemp::lst::Nil>(
          l.v())) {
    return 0;
  } else {
    const auto &[a0, _] =
        std::get<typename LoopifyComputedScrutineeTemp::lst::Cons>(l.v());
    return a0;
  }
}

LoopifyComputedScrutineeTemp::lst
LoopifyComputedScrutineeTemp::wrap(uint64_t m,
                                   const LoopifyComputedScrutineeTemp::lst &l) {
  return lst::cons(UINT64_C(7), lst::cons(m, l));
}

uint64_t
LoopifyComputedScrutineeTemp::walk(uint64_t n,
                                   const LoopifyComputedScrutineeTemp::lst &l) {
  // Explicit stack replaces the non-tail recursion of walk: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    LoopifyComputedScrutineeTemp::lst l;
    uint64_t n;
  };

  struct _after_walk_in_Cons {
    uint64_t a0;
    LoopifyComputedScrutineeTemp::lst l;
  };

  using _frame = std::variant<_call, _after_walk_in_Cons>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      LoopifyComputedScrutineeTemp::lst l = std::move(_f.l);
      uint64_t n = _f.n;
      if (n <= 0) {
        _result = 0;
      } else {
        uint64_t m = n - 1;
        auto &&_sv = wrap(m, l);
        if (std::holds_alternative<
                typename LoopifyComputedScrutineeTemp::lst::Nil>(_sv.v())) {
          _result = 0;
        } else {
          const auto &[a0, a1] =
              std::get<typename LoopifyComputedScrutineeTemp::lst::Cons>(
                  _sv.v());
          _stack.emplace_back(_after_walk_in_Cons{a0, std::move(l)});
          _stack.emplace_back(_call{*a1, m});
        }
      }
    } else {
      auto _f = std::move(std::get<_after_walk_in_Cons>(_popped));
      _stack.pop_back();
      uint64_t a0 = _f.a0;
      LoopifyComputedScrutineeTemp::lst l = std::move(_f.l);
      _result = a0 + hd(std::move(l)) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyComputedScrutineeTemp::go(uint64_t n) {
  return walk(n, lst::nil());
}
