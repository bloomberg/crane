#include "loopify_numbers.h"

uint64_t LoopifyNumbers::factorial(uint64_t n) {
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
        uint64_t m = n - 1;
        _stack.emplace_back(_after_factorial{n});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [n] = std::move(std::get<_after_factorial>(_popped));
      _stack.pop_back();
      _result = n * _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::fib(uint64_t n) {
  // Explicit stack for the non-tail recursion of fib.
  struct _call {
    uint64_t n;
  };

  struct _after_first_fib {
    uint64_t m;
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
          uint64_t m = n_ - 1;
          _stack.emplace_back(_after_first_fib{m});
          _stack.emplace_back(_call{n_});
        }
      }
    } else if (std::holds_alternative<_after_first_fib>(_popped)) {
      auto [m] = std::move(std::get<_after_first_fib>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_fib{_result});
      _stack.emplace_back(_call{m});
    } else {
      auto [fib_n_] = std::move(std::get<_after_second_fib>(_popped));
      _stack.pop_back();
      _result = fib_n_ + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::tribonacci_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of tribonacci_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_tribonacci_fuel {
    uint64_t f;
    uint64_t m;
  };

  struct _after_second_tribonacci_fuel {
    uint64_t f;
    uint64_t m;
    uint64_t tribonacci_fuel_result;
  };

  struct _after_third_tribonacci_fuel {
    uint64_t tribonacci_fuel_result_0;
    uint64_t tribonacci_fuel_result_1;
  };

  using _frame =
      std::variant<_call, _after_first_tribonacci_fuel,
                   _after_second_tribonacci_fuel, _after_third_tribonacci_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = 0;
        } else {
          uint64_t n0 = n - 1;
          if (n0 == 0) {
            _result = 0;
          } else {
            uint64_t n1 = n0 - 1;
            if (n1 == 0) {
              _result = 1;
            } else {
              uint64_t m = n1 - 1;
              _stack.emplace_back(_after_first_tribonacci_fuel{f, m});
              _stack.emplace_back(_call{m + 1 + 1, f});
            }
          }
        }
      }
    } else if (std::holds_alternative<_after_first_tribonacci_fuel>(_popped)) {
      auto [f, m] = std::move(std::get<_after_first_tribonacci_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tribonacci_fuel{f, m, _result});
      _stack.emplace_back(_call{m + 1, f});
    } else if (std::holds_alternative<_after_second_tribonacci_fuel>(_popped)) {
      auto [f, m, tribonacci_fuel_result] =
          std::move(std::get<_after_second_tribonacci_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_third_tribonacci_fuel{tribonacci_fuel_result, _result});
      _stack.emplace_back(_call{m, f});
    } else {
      auto [tribonacci_fuel_result_0, tribonacci_fuel_result_1] =
          std::move(std::get<_after_third_tribonacci_fuel>(_popped));
      _stack.pop_back();
      _result = tribonacci_fuel_result_0 + (tribonacci_fuel_result_1 + _result);
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::tribonacci(uint64_t n) {
  return tribonacci_fuel(100, n);
}

uint64_t LoopifyNumbers::gcd_fuel(uint64_t fuel, uint64_t a, uint64_t b) {
  // Tail recursion as a loop.
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (b == 0) {
      return a;
    }
    uint64_t _next_b = b != 0 ? a % b : a;
    uint64_t _next_a = b;
    fuel = f;
    b = _next_b;
    a = _next_a;
  }
  return a;
}

uint64_t LoopifyNumbers::gcd(uint64_t a, uint64_t b) {
  return gcd_fuel(a + b, a, b);
}

uint64_t LoopifyNumbers::binomial(uint64_t n, uint64_t k) {
  // Explicit stack for the non-tail recursion of binomial.
  struct _call {
    uint64_t k;
    uint64_t n;
  };

  struct _after_first_binomial {
    uint64_t k;
    uint64_t n_;
  };

  struct _after_second_binomial {
    uint64_t binomial_result;
  };

  using _frame =
      std::variant<_call, _after_first_binomial, _after_second_binomial>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [k, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        if (k == 0) {
          _result = 1;
        } else {
          _result = 0;
        }
      } else {
        uint64_t n_ = n - 1;
        if (k == 0) {
          _result = 1;
        } else {
          uint64_t k_ = k - 1;
          _stack.emplace_back(_after_first_binomial{k, n_});
          _stack.emplace_back(_call{k_, n_});
        }
      }
    } else if (std::holds_alternative<_after_first_binomial>(_popped)) {
      auto [k, n_] = std::move(std::get<_after_first_binomial>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_binomial{_result});
      _stack.emplace_back(_call{k, n_});
    } else {
      auto [binomial_result] =
          std::move(std::get<_after_second_binomial>(_popped));
      _stack.pop_back();
      _result = binomial_result + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::pascal(uint64_t row, uint64_t col) {
  // Explicit stack for the non-tail recursion of pascal.
  struct _call {
    uint64_t col;
    uint64_t row;
  };

  struct _after_first_pascal {
    uint64_t c;
    uint64_t r;
  };

  struct _after_second_pascal {
    uint64_t pascal_result;
  };

  using _frame = std::variant<_call, _after_first_pascal, _after_second_pascal>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{col, row});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [col, row] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (col == 0) {
        _result = 1;
      } else {
        uint64_t c = col - 1;
        if (row == 0) {
          _result = 0;
        } else {
          uint64_t r = row - 1;
          _stack.emplace_back(_after_first_pascal{c, r});
          _stack.emplace_back(_call{c, r});
        }
      }
    } else if (std::holds_alternative<_after_first_pascal>(_popped)) {
      auto [c, r] = std::move(std::get<_after_first_pascal>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_pascal{_result});
      _stack.emplace_back(_call{c + 1, r});
    } else {
      auto [pascal_result] = std::move(std::get<_after_second_pascal>(_popped));
      _stack.pop_back();
      _result = pascal_result + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::ackermann_fuel(uint64_t fuel, uint64_t m, uint64_t n) {
  // Explicit stack for the non-tail recursion of ackermann_fuel.
  struct _call {
    uint64_t n;
    uint64_t m;
    uint64_t fuel;
  };

  struct _after_first_ackermann_fuel {
    uint64_t f;
    uint64_t m_;
  };

  using _frame = std::variant<_call, _after_first_ackermann_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, m, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, m, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (m == 0) {
          _result = n + 1;
        } else {
          uint64_t m_ = m - 1;
          if (n == 0) {
            _stack.emplace_back(_call{UINT64_C(1), m_, f});
          } else {
            uint64_t n_ = n - 1;
            _stack.emplace_back(_after_first_ackermann_fuel{f, m_});
            _stack.emplace_back(_call{n_, m, f});
          }
        }
      }
    } else {
      auto [f, m_] = std::move(std::get<_after_first_ackermann_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call{_result, m_, f});
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::ack(uint64_t m, uint64_t n) {
  return ackermann_fuel(1000, m, n);
}

uint64_t LoopifyNumbers::collatz_length_fuel(uint64_t fuel, uint64_t n) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (n == 1) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    }
    if (n % 2 == 0) {
      ++_pending;
      n = n / 2;
    } else {
      ++_pending;
      n = 3 * n + 1;
    }
    fuel = f;
  }
  uint64_t _result = 0;
  while (_pending != 0) {
    ++_result;
    --_pending;
  }
  return _result;
}

uint64_t LoopifyNumbers::collatz_length(uint64_t n) {
  return collatz_length_fuel(1000, n);
}

uint64_t LoopifyNumbers::digitsum_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of digitsum_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_digitsum_fuel {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_digitsum_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = 0;
        } else {
          _stack.emplace_back(_after_digitsum_fuel{n});
          _stack.emplace_back(_call{n / UINT64_C(10), f});
        }
      }
    } else {
      auto [n] = std::move(std::get<_after_digitsum_fuel>(_popped));
      _stack.pop_back();
      _result = n % UINT64_C(10) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::digitsum(uint64_t n) { return digitsum_fuel(100, n); }

uint64_t LoopifyNumbers::dec_to_bin_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of dec_to_bin_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_dec_to_bin_fuel {
    uint64_t digit;
  };

  using _frame = std::variant<_call, _after_dec_to_bin_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = 0;
        } else {
          uint64_t digit = n % UINT64_C(2);
          _stack.emplace_back(_after_dec_to_bin_fuel{digit});
          _stack.emplace_back(_call{n / UINT64_C(2), f});
        }
      }
    } else {
      auto [digit] = std::move(std::get<_after_dec_to_bin_fuel>(_popped));
      _stack.pop_back();
      _result = digit + 10 * _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::dec_to_bin(uint64_t n) {
  return dec_to_bin_fuel(100, n);
}

uint64_t LoopifyNumbers::sum_to(uint64_t n) {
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
        uint64_t m = n - 1;
        _stack.emplace_back(_after_sum_to{n});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [n] = std::move(std::get<_after_sum_to>(_popped));
      _stack.pop_back();
      _result = n + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::sum_squares(uint64_t n) {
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
        uint64_t m = n - 1;
        _stack.emplace_back(_after_sum_squares{n});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [n] = std::move(std::get<_after_sum_squares>(_popped));
      _stack.pop_back();
      _result = n * n + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::alternating_sum(bool sign, uint64_t acc, uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t new_acc;
    if (sign) {
      new_acc = acc + n;
    } else {
      new_acc = std::sub_sat(acc, n);
    }
    --n;
    acc = new_acc;
    sign = !sign;
  }
  return acc;
}

uint64_t LoopifyNumbers::staircase_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of staircase_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_staircase_fuel {
    uint64_t f;
    uint64_t m;
  };

  struct _after_second_staircase_fuel {
    uint64_t f;
    uint64_t m;
    uint64_t staircase_fuel_result;
  };

  struct _after_third_staircase_fuel {
    uint64_t staircase_fuel_result_0;
    uint64_t staircase_fuel_result_1;
  };

  using _frame =
      std::variant<_call, _after_first_staircase_fuel,
                   _after_second_staircase_fuel, _after_third_staircase_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = 1;
        } else {
          uint64_t n0 = n - 1;
          if (n0 == 0) {
            _result = 1;
          } else {
            uint64_t n1 = n0 - 1;
            if (n1 == 0) {
              _result = 2;
            } else {
              uint64_t m = n1 - 1;
              _stack.emplace_back(_after_first_staircase_fuel{f, m});
              _stack.emplace_back(_call{m + 1 + 1, f});
            }
          }
        }
      }
    } else if (std::holds_alternative<_after_first_staircase_fuel>(_popped)) {
      auto [f, m] = std::move(std::get<_after_first_staircase_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_staircase_fuel{f, m, _result});
      _stack.emplace_back(_call{m + 1, f});
    } else if (std::holds_alternative<_after_second_staircase_fuel>(_popped)) {
      auto [f, m, staircase_fuel_result] =
          std::move(std::get<_after_second_staircase_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_third_staircase_fuel{staircase_fuel_result, _result});
      _stack.emplace_back(_call{m, f});
    } else {
      auto [staircase_fuel_result_0, staircase_fuel_result_1] =
          std::move(std::get<_after_third_staircase_fuel>(_popped));
      _stack.pop_back();
      _result = staircase_fuel_result_0 + (staircase_fuel_result_1 + _result);
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::staircase(uint64_t n) {
  return staircase_fuel(100, n);
}

uint64_t LoopifyNumbers::iterate_pred(uint64_t n) {
  return church(
      n,
      [](uint64_t x) -> uint64_t {
        if (x == 0) {
          return 0;
        }
        uint64_t m = x - 1;
        return m;
      },
      n);
}

uint64_t LoopifyNumbers::sum_while_positive(uint64_t n) { return sum_to(n); }

uint64_t LoopifyNumbers::count_down_by_fuel(uint64_t fuel, uint64_t k,
                                            uint64_t n) {
  // Explicit stack for the non-tail recursion of count_down_by_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_count_down_by_fuel {};

  using _frame = std::variant<_call, _after_count_down_by_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = 1;
        } else if (n < k) {
          _result = 1;
        } else {
          _stack.emplace_back(_after_count_down_by_fuel{});
          _stack.emplace_back(_call{std::sub_sat<uint64_t>(n, k), f});
        }
      }
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::count_down_by(uint64_t k, uint64_t n) {
  return count_down_by_fuel(100, k, n);
}

uint64_t LoopifyNumbers::mixed_arith_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of mixed_arith_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_mixed_arith_fuel {
    uint64_t f;
    uint64_t m;
  };

  struct _after_second_mixed_arith_fuel {
    uint64_t f;
    uint64_t m;
    uint64_t mixed_arith_fuel_result;
  };

  struct _after_third_mixed_arith_fuel {
    uint64_t mixed_arith_fuel_result_0;
    uint64_t mixed_arith_fuel_result_1;
  };

  using _frame = std::variant<_call, _after_first_mixed_arith_fuel,
                              _after_second_mixed_arith_fuel,
                              _after_third_mixed_arith_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 1;
      } else {
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = 1;
        } else {
          uint64_t n0 = n - 1;
          if (n0 == 0) {
            _result = 1;
          } else {
            uint64_t n_ = n0 - 1;
            if (n_ == 0) {
              _result = 1;
            } else {
              uint64_t m = n_ - 1;
              _stack.emplace_back(_after_first_mixed_arith_fuel{f, m});
              _stack.emplace_back(_call{n_, f});
            }
          }
        }
      }
    } else if (std::holds_alternative<_after_first_mixed_arith_fuel>(_popped)) {
      auto [f, m] = std::move(std::get<_after_first_mixed_arith_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_mixed_arith_fuel{f, m, _result});
      _stack.emplace_back(_call{m, f});
    } else if (std::holds_alternative<_after_second_mixed_arith_fuel>(_popped)) {
      auto [f, m, mixed_arith_fuel_result] =
          std::move(std::get<_after_second_mixed_arith_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_third_mixed_arith_fuel{mixed_arith_fuel_result, _result});
      _stack.emplace_back(_call{
          m == UINT64_C(0) ? 0 : std::sub_sat<uint64_t>(m, UINT64_C(1)), f});
    } else {
      auto [mixed_arith_fuel_result_0, mixed_arith_fuel_result_1] =
          std::move(std::get<_after_third_mixed_arith_fuel>(_popped));
      _stack.pop_back();
      _result = mixed_arith_fuel_result_0 * mixed_arith_fuel_result_1 + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::mixed_arith(uint64_t n) {
  return mixed_arith_fuel(1000, n);
}

bool LoopifyNumbers::is_even_fuel(uint64_t fuel, uint64_t n) {
  // Tail recursion as a loop.
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (n == 0) {
      return true;
    }
    uint64_t n0 = std::sub_sat(n, UINT64_C(1));
    if (f == 0) {
      return false;
    }
    uint64_t f0 = f - 1;
    if (n0 == 0) {
      return false;
    }
    n = std::sub_sat(n0, UINT64_C(1));
    fuel = f0;
  }
  return true;
}

bool LoopifyNumbers::is_odd_fuel(uint64_t fuel, uint64_t n) {
  // Tail recursion as a loop.
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (n == 0) {
      return false;
    }
    uint64_t n0 = std::sub_sat(n, UINT64_C(1));
    if (f == 0) {
      return true;
    }
    uint64_t f0 = f - 1;
    if (n0 == 0) {
      return true;
    }
    n = std::sub_sat(n0, UINT64_C(1));
    fuel = f0;
  }
  return false;
}

bool LoopifyNumbers::is_even(uint64_t n) { return is_even_fuel(1000, n); }

bool LoopifyNumbers::is_odd(uint64_t n) { return is_odd_fuel(1000, n); }

uint64_t LoopifyNumbers::power(uint64_t b, uint64_t e) {
  // Explicit stack for the non-tail recursion of power.
  struct _call {
    uint64_t e;
  };

  struct _after_power {};

  using _frame = std::variant<_call, _after_power>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [e] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (e == 0) {
        _result = 1;
      } else {
        uint64_t e_ = e - 1;
        _stack.emplace_back(_after_power{});
        _stack.emplace_back(_call{e_});
      }
    } else {
      _stack.pop_back();
      _result = b * _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::power_mod_fuel(uint64_t fuel, uint64_t b, uint64_t e,
                                        uint64_t m) {
  // Explicit stack for the non-tail recursion of power_mod_fuel.
  struct _call {
    uint64_t e;
    uint64_t fuel;
  };

  struct _after_power_mod_fuel {};

  struct _after_power_mod_fuel_in_false {};

  using _frame = std::variant<_call, _after_power_mod_fuel,
                              _after_power_mod_fuel_in_false>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{e, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [e, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (e == UINT64_C(0)) {
          _result = 1;
        } else {
          if (e % UINT64_C(2) == UINT64_C(0)) {
            _stack.emplace_back(_after_power_mod_fuel{});
          } else {
            _stack.emplace_back(_after_power_mod_fuel_in_false{});
          }
          _stack.emplace_back(_call{e / UINT64_C(2), f});
        }
      }
    } else if (std::holds_alternative<_after_power_mod_fuel>(_popped)) {
      _stack.pop_back();
      uint64_t half = _result;
      auto _once1 = half * half;
      _result = (m != 0 ? _once1 % m : _once1);
    } else {
      _stack.pop_back();
      uint64_t half = _result;
      auto _once2 = b * (half * half);
      _result = (m != 0 ? _once2 % m : _once2);
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::power_mod(uint64_t b, uint64_t e, uint64_t m) {
  return power_mod_fuel(1000, b, e, m);
}

uint64_t LoopifyNumbers::sum_divisors_aux(uint64_t n, uint64_t k) {
  // Explicit stack for the non-tail recursion of sum_divisors_aux.
  struct _call {
    uint64_t k;
  };

  struct _after_sum_divisors_aux {
    uint64_t k;
  };

  using _frame = std::variant<_call, _after_sum_divisors_aux>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [k] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (k == 0) {
        _result = 0;
      } else {
        uint64_t k_ = k - 1;
        if (k_ == 0) {
          _result = 0;
        } else {
          if ((k != 0 ? n % k : n) == UINT64_C(0)) {
            _stack.emplace_back(_after_sum_divisors_aux{k});
          }
          _stack.emplace_back(_call{k_});
        }
      }
    } else {
      auto [k] = std::move(std::get<_after_sum_divisors_aux>(_popped));
      _stack.pop_back();
      _result = k + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::sum_divisors(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  if (n_ == 0) {
    return 0;
  }
  return sum_divisors_aux(n_, std::sub_sat(n_, UINT64_C(1)));
}

uint64_t LoopifyNumbers::sum_odd_indices_fuel(uint64_t fuel,
                                              const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_odd_indices_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t fuel;
  };

  struct _call_sum_even_indices_fuel_entry {
    const List<uint64_t> *l0;
    uint64_t fuel0;
  };

  struct _after_sum_even_indices_fuel_entry {
    uint64_t x;
  };

  using _frame = std::variant<_call, _call_sum_even_indices_fuel_entry,
                              _after_sum_even_indices_fuel_entry>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_sum_even_indices_fuel_entry{x});
          _stack.emplace_back(_call_sum_even_indices_fuel_entry{xs.get(), f});
        }
      }
    } else if (
            std::holds_alternative<_call_sum_even_indices_fuel_entry>(_popped)) {
      auto [l0_ptr, fuel0] =
          std::move(std::get<_call_sum_even_indices_fuel_entry>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l0 = *l0_ptr;
      if (fuel0 == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel0 - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l0.v())) {
          _result = 0;
        } else {
          const auto &[_, xs] = std::get<List<uint64_t>::Cons>(l0.v());
          _stack.emplace_back(_call{xs.get(), f});
        }
      }
    } else {
      auto [x] =
          std::move(std::get<_after_sum_even_indices_fuel_entry>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::sum_even_indices_fuel(uint64_t fuel,
                                               const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_even_indices_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t fuel;
  };

  struct _after_sum_even_indices_fuel {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_even_indices_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[_, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (f == 0) {
            _result = 0;
          } else {
            uint64_t f0 = f - 1;
            auto &&_sv0 = *xs;
            if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
              _result = 0;
            } else {
              const auto &[x, xs0] = std::get<List<uint64_t>::Cons>(_sv0.v());
              _stack.emplace_back(_after_sum_even_indices_fuel{x});
              _stack.emplace_back(_call{xs0.get(), f0});
            }
          }
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_even_indices_fuel>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumbers::sum_odd_indices(const List<uint64_t> &l) {
  return sum_odd_indices_fuel(l.length(), l);
}

uint64_t LoopifyNumbers::sum_even_indices(const List<uint64_t> &l) {
  return sum_even_indices_fuel(l.length(), l);
}

List<uint64_t> LoopifyNumbers::collatz_list_fuel(uint64_t fuel, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (true) {
    if (fuel == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (n == 1) {
      auto _value = List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    if (n % 2 == 0) {
      auto _cell = List<uint64_t>::Cons(n, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      n = n / 2;
      fuel = f;
      continue;
    }
    if (n % 3 == 0) {
      auto _cell = List<uint64_t>::Cons(n, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      n = n / 3;
      fuel = f;
      continue;
    } else {
      auto _cell = List<uint64_t>::Cons(n, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      n = 3 * n + 1;
      fuel = f;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyNumbers::collatz_list(uint64_t n) {
  return collatz_list_fuel(1000, n);
}

uint64_t LoopifyNumbers::sum_divisible_by(uint64_t k, uint64_t n) {
  // Explicit stack for the non-tail recursion of sum_divisible_by.
  struct _call {
    uint64_t n;
  };

  struct _after_sum_divisible_by {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_sum_divisible_by>;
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
        uint64_t m = n - 1;
        if ((k != 0 ? n % k : n) == UINT64_C(0)) {
          _stack.emplace_back(_after_sum_divisible_by{n});
        }
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [n] = std::move(std::get<_after_sum_divisible_by>(_popped));
      _stack.pop_back();
      _result = n + _result;
    }
  }
  return _result;
}
