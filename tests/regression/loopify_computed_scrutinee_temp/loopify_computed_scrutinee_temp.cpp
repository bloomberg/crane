#include "loopify_computed_scrutinee_temp.h"

uint64_t
LoopifyComputedScrutineeTemp::hd(const LoopifyComputedScrutineeTemp::lst &l) {
  if (std::holds_alternative<LoopifyComputedScrutineeTemp::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, _] =
        std::get<LoopifyComputedScrutineeTemp::lst::Cons>(l.v());
    return x;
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
  // Explicit stack for the non-tail recursion of walk.
  struct _call {
    LoopifyComputedScrutineeTemp::lst l;
    uint64_t n;
  };

  struct _after_walk {
    uint64_t x;
    LoopifyComputedScrutineeTemp::lst l;
  };

  using _frame = std::variant<_call, _after_walk>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 0;
      } else {
        uint64_t m = n - 1;
        auto &&_sv = wrap(m, l);
        if (std::holds_alternative<LoopifyComputedScrutineeTemp::lst::Nil>(
                _sv.v())) {
          _result = 0;
        } else {
          const auto &[x, t] =
              std::get<LoopifyComputedScrutineeTemp::lst::Cons>(_sv.v());
          _stack.emplace_back(_after_walk{x, std::move(l)});
          _stack.emplace_back(_call{*t, m});
        }
      }
    } else {
      auto [x, l] = std::move(std::get<_after_walk>(_popped));
      _stack.pop_back();
      _result = x + hd(l) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyComputedScrutineeTemp::go(uint64_t n) {
  return walk(n, lst::nil());
}
