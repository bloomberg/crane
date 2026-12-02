#include "st_fibonacci.h"

uint64_t STFibonacci::fib_ST(uint64_t n) {
  if (n < 2) {
    return n;
  }
  uint64_t x = 0;
  uint64_t y = 1;
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t x_ = x;
    x = y;
    y = x_ + y;
    --n;
  }
  return x;
}

uint64_t STFibonacci::fib_fun(uint64_t n) {
  // Explicit stack for the non-tail recursion of fib_fun.
  struct _call {
    uint64_t n;
  };

  struct _after_first_fib_fun {
    uint64_t m;
  };

  struct _after_second_fib_fun {
    uint64_t fib_fun_m0;
  };

  using _frame =
      std::variant<_call, _after_first_fib_fun, _after_second_fib_fun>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 0;
      } else {
        uint64_t m0 = n - 1;
        if (m0 == 0) {
          _result = 1;
        } else {
          uint64_t m = m0 - 1;
          _stack.emplace_back(_after_first_fib_fun{m});
          _stack.emplace_back(_call{m0});
        }
      }
    } else if (std::holds_alternative<_after_first_fib_fun>(_popped)) {
      auto [m] = std::move(std::get<_after_first_fib_fun>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_fib_fun{_result});
      _stack.emplace_back(_call{m});
    } else {
      auto [fib_fun_m0] = std::move(std::get<_after_second_fib_fun>(_popped));
      _stack.pop_back();
      _result = fib_fun_m0 + _result;
    }
  }
  return _result;
}
