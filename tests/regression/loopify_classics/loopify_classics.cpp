#include "loopify_classics.h"

uint64_t LoopifyClassics::factorial(uint64_t n) {
  // Explicit stack for the non-tail recursion of factorial.
  struct _call {
    uint64_t n;
  };

  struct _after_factorial {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_factorial>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 1;
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_factorial{n});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [n] = std::move(std::get<_after_factorial>(_popped));
      _stack.pop_back();
      _result = n * _result;
    }
  }
  return _result;
}

uint64_t LoopifyClassics::fib(uint64_t n) {
  // Explicit stack for the non-tail recursion of fib.
  struct _call {
    uint64_t n;
  };

  struct _after_first_fib {
    uint64_t n_p;
  };

  struct _after_second_fib {
    uint64_t fib_n_;
  };

  using _frame = std::variant<_call, _after_first_fib, _after_second_fib>;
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
        uint64_t n_ = n - 1;
        if (n_ == 0) {
          _result = 1;
        } else {
          uint64_t n_p = n_ - 1;
          _stack.emplace_back(_after_first_fib{n_p});
          _stack.emplace_back(_call{n_});
        }
      }
    } else if (std::holds_alternative<_after_first_fib>(_popped)) {
      auto [n_p] = std::move(std::get<_after_first_fib>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_fib{_result});
      _stack.emplace_back(_call{n_p});
    } else {
      auto [fib_n_] = std::move(std::get<_after_second_fib>(_popped));
      _stack.pop_back();
      _result = fib_n_ + _result;
    }
  }
  return _result;
}

uint64_t LoopifyClassics::ack_fuel(uint64_t fuel, uint64_t m, uint64_t n) {
  // Explicit stack for the non-tail recursion of ack_fuel.
  struct _call {
    uint64_t n;
    uint64_t m;
    uint64_t fuel;
  };

  struct _after_first_ack_fuel {
    uint64_t m;
    uint64_t fuel_;
  };

  using _frame = std::variant<_call, _after_first_ack_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, m, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, m, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = n + UINT64_C(1);
      } else {
        uint64_t fuel_ = fuel - 1;
        if (m == UINT64_C(0)) {
          _result = n + UINT64_C(1);
        } else if (n == UINT64_C(0)) {
          _stack.emplace_back(
              _call{UINT64_C(1), std::sub_sat<uint64_t>(m, UINT64_C(1)),
                    fuel_});
        } else {
          _stack.emplace_back(_after_first_ack_fuel{m, fuel_});
          _stack.emplace_back(
              _call{std::sub_sat<uint64_t>(n, UINT64_C(1)), m, fuel_});
        }
      }
    } else {
      auto [m, fuel_] = std::move(std::get<_after_first_ack_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _call{_result, std::sub_sat<uint64_t>(m, UINT64_C(1)), fuel_});
    }
  }
  return _result;
}

uint64_t LoopifyClassics::ack(uint64_t m, uint64_t n) {
  return ack_fuel(100 * (m + 1) * (n + 1), m, n);
}

uint64_t LoopifyClassics::binomial_fuel(uint64_t fuel, uint64_t n, uint64_t k) {
  // Explicit stack for the non-tail recursion of binomial_fuel.
  struct _call {
    uint64_t k;
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_binomial_fuel {
    uint64_t n;
    uint64_t k;
    uint64_t fuel_;
  };

  struct _after_second_binomial_fuel {
    uint64_t binomial_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_binomial_fuel,
                              _after_second_binomial_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k, n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [k, n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 1;
      } else {
        uint64_t fuel_ = fuel - 1;
        if (k == UINT64_C(0) || k == n) {
          _result = 1;
        } else {
          _stack.emplace_back(_after_first_binomial_fuel{n, k, fuel_});
          _stack.emplace_back(
              _call{std::sub_sat<uint64_t>(k, UINT64_C(1)),
                    std::sub_sat<uint64_t>(n, UINT64_C(1)), fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_binomial_fuel>(_popped)) {
      auto [n, k, fuel_] =
          std::move(std::get<_after_first_binomial_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_binomial_fuel{_result});
      _stack.emplace_back(
          _call{k, std::sub_sat<uint64_t>(n, UINT64_C(1)), fuel_});
    } else {
      auto [binomial_fuel_result] =
          std::move(std::get<_after_second_binomial_fuel>(_popped));
      _stack.pop_back();
      _result = binomial_fuel_result + _result;
    }
  }
  return _result;
}

uint64_t LoopifyClassics::binomial(uint64_t n, uint64_t k) {
  return binomial_fuel(n * k, n, k);
}

uint64_t LoopifyClassics::pascal_fuel(uint64_t fuel, uint64_t row,
                                      uint64_t col) {
  return binomial_fuel(fuel, row, col);
}

uint64_t LoopifyClassics::pascal(uint64_t row, uint64_t col) {
  return pascal_fuel(row * col, row, col);
}

uint64_t LoopifyClassics::gcd_fuel(uint64_t fuel, uint64_t a, uint64_t b) {
  // Tail recursion as a loop.
  while (fuel != 0) {
    uint64_t fuel_ = fuel - 1;
    if (b == 0) {
      return a;
    }
    uint64_t _next_b = b != 0 ? a % b : a;
    uint64_t _next_a = b;
    fuel = fuel_;
    b = _next_b;
    a = _next_a;
  }
  return a;
}

uint64_t LoopifyClassics::gcd(uint64_t a, uint64_t b) {
  return gcd_fuel(a + b, a, b);
}

uint64_t LoopifyClassics::power(uint64_t base, uint64_t exp) {
  // Explicit stack for the non-tail recursion of power.
  struct _call {
    uint64_t exp;
  };

  struct _after_power {};

  using _frame = std::variant<_call, _after_power>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{exp});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [exp] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (exp == 0) {
        _result = 1;
      } else {
        uint64_t exp_ = exp - 1;
        _stack.emplace_back(_after_power{});
        _stack.emplace_back(_call{exp_});
      }
    } else {
      _stack.pop_back();
      _result = base * _result;
    }
  }
  return _result;
}

uint64_t LoopifyClassics::sum_to(uint64_t n) {
  // Explicit stack for the non-tail recursion of sum_to.
  struct _call {
    uint64_t n;
  };

  struct _after_sum_to {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_sum_to>;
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
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_sum_to{n});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [n] = std::move(std::get<_after_sum_to>(_popped));
      _stack.pop_back();
      _result = n + _result;
    }
  }
  return _result;
}

uint64_t LoopifyClassics::sum_squares(uint64_t n) {
  // Explicit stack for the non-tail recursion of sum_squares.
  struct _call {
    uint64_t n;
  };

  struct _after_sum_squares {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_sum_squares>;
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
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_sum_squares{n});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [n] = std::move(std::get<_after_sum_squares>(_popped));
      _stack.pop_back();
      _result = n * n + _result;
    }
  }
  return _result;
}
