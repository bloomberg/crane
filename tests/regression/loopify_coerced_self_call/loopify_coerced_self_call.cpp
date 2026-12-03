#include "loopify_coerced_self_call.h"

Nat::EvenT Nat::EvenT_2(uint64_t, uint64_t h0) {
  // Precondition: n == (2 * m)
  const uint64_t &x = h0;
  return x + 1;
}

Nat::EvenT Nat::even_EvenT(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_even_EvenT {
    uint64_t n1;
  };

  using _frame = std::variant<_call, _after_even_EvenT>;
  Nat::EvenT _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = EvenT_0;
      } else {
        uint64_t n0 = n - 1;
        if (n0 == 0) {
          throw std::logic_error("absurd case");
        } else {
          uint64_t n1 = n0 - 1;
          _stack.emplace_back(_after_even_EvenT{n1});
          _stack.emplace_back(_call{n1});
        }
      }
    } else {
      auto [n1] = std::move(std::get<_after_even_EvenT>(_popped));
      _stack.pop_back();
      Nat::EvenT he = std::move(_result);
      _result = EvenT_2(n1, std::move(he));
    }
  }
  return _result;
}

uint64_t LoopifyCoercedSelfCall::half(uint64_t n) { return Nat::even_EvenT(n); }
