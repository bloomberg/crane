#include "loopify_numeric_sequences.h"

uint64_t LoopifyNumericSequences::collatz_length_fuel(uint64_t fuel,
                                                      uint64_t n) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  while (fuel != 0) {
    uint64_t fuel_ = fuel - 1;
    if (n <= 1) {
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
    fuel = fuel_;
  }
  uint64_t _result = 0;
  while (_pending != 0) {
    ++_result;
    --_pending;
  }
  return _result;
}

uint64_t LoopifyNumericSequences::collatz_length(uint64_t n) {
  return collatz_length_fuel(n * 100, n);
}

List<uint64_t> LoopifyNumericSequences::collatz_sequence_fuel(uint64_t fuel,
                                                              uint64_t n) {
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
    uint64_t fuel_ = fuel - 1;
    if (n <= 1) {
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
      fuel = fuel_;
      continue;
    } else {
      auto _cell = List<uint64_t>::Cons(n, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      n = 3 * n + 1;
      fuel = fuel_;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyNumericSequences::collatz_sequence(uint64_t n) {
  return collatz_sequence_fuel(n * 100, n);
}

uint64_t LoopifyNumericSequences::tribonacci_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of tribonacci_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_tribonacci_fuel {
    uint64_t n;
    uint64_t fuel_;
  };

  struct _after_second_tribonacci_fuel {
    uint64_t n;
    uint64_t fuel_;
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
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = 0;
        } else if (n == UINT64_C(1)) {
          _result = 0;
        } else if (n == UINT64_C(2)) {
          _result = 1;
        } else {
          _stack.emplace_back(_after_first_tribonacci_fuel{n, fuel_});
          _stack.emplace_back(
              _call{std::sub_sat<uint64_t>(n, UINT64_C(1)), fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_tribonacci_fuel>(_popped)) {
      auto [n, fuel_] =
          std::move(std::get<_after_first_tribonacci_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tribonacci_fuel{n, fuel_, _result});
      _stack.emplace_back(_call{std::sub_sat<uint64_t>(n, UINT64_C(2)), fuel_});
    } else if (std::holds_alternative<_after_second_tribonacci_fuel>(_popped)) {
      auto [n, fuel_, tribonacci_fuel_result] =
          std::move(std::get<_after_second_tribonacci_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_third_tribonacci_fuel{tribonacci_fuel_result, _result});
      _stack.emplace_back(_call{std::sub_sat<uint64_t>(n, UINT64_C(3)), fuel_});
    } else {
      auto [tribonacci_fuel_result_0, tribonacci_fuel_result_1] =
          std::move(std::get<_after_third_tribonacci_fuel>(_popped));
      _stack.pop_back();
      _result = tribonacci_fuel_result_0 + tribonacci_fuel_result_1 + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericSequences::tribonacci(uint64_t n) {
  return tribonacci_fuel(n * 3, n);
}

uint64_t LoopifyNumericSequences::staircase_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of staircase_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_staircase_fuel {
    uint64_t n;
    uint64_t fuel_;
  };

  struct _after_second_staircase_fuel {
    uint64_t n;
    uint64_t fuel_;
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
        _result = 1;
      } else {
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = 1;
        } else if (n == UINT64_C(1)) {
          _result = 1;
        } else {
          _stack.emplace_back(_after_first_staircase_fuel{n, fuel_});
          _stack.emplace_back(
              _call{std::sub_sat<uint64_t>(n, UINT64_C(1)), fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_staircase_fuel>(_popped)) {
      auto [n, fuel_] =
          std::move(std::get<_after_first_staircase_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_staircase_fuel{n, fuel_, _result});
      _stack.emplace_back(_call{std::sub_sat<uint64_t>(n, UINT64_C(2)), fuel_});
    } else if (std::holds_alternative<_after_second_staircase_fuel>(_popped)) {
      auto [n, fuel_, staircase_fuel_result] =
          std::move(std::get<_after_second_staircase_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_third_staircase_fuel{staircase_fuel_result, _result});
      _stack.emplace_back(_call{std::sub_sat<uint64_t>(n, UINT64_C(3)), fuel_});
    } else {
      auto [staircase_fuel_result_0, staircase_fuel_result_1] =
          std::move(std::get<_after_third_staircase_fuel>(_popped));
      _stack.pop_back();
      _result = staircase_fuel_result_0 + staircase_fuel_result_1 + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericSequences::staircase(uint64_t n) {
  return staircase_fuel(n * 3, n);
}

uint64_t LoopifyNumericSequences::digitsum_fuel(uint64_t fuel, uint64_t n) {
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
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = 0;
        } else {
          _stack.emplace_back(_after_digitsum_fuel{n});
          _stack.emplace_back(_call{n / UINT64_C(10), fuel_});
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

uint64_t LoopifyNumericSequences::digitsum(uint64_t n) {
  return digitsum_fuel(n + 1, n);
}

uint64_t LoopifyNumericSequences::dec_to_bin_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of dec_to_bin_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_dec_to_bin_fuel {
    uint64_t n;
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
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = 0;
        } else {
          _stack.emplace_back(_after_dec_to_bin_fuel{n});
          _stack.emplace_back(_call{n / UINT64_C(2), fuel_});
        }
      }
    } else {
      auto [n] = std::move(std::get<_after_dec_to_bin_fuel>(_popped));
      _stack.pop_back();
      _result = n % UINT64_C(2) + 10 * _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericSequences::dec_to_bin(uint64_t n) {
  return dec_to_bin_fuel(n + 1, n);
}

uint64_t LoopifyNumericSequences::alternate_sum(bool sign, uint64_t acc,
                                                const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return acc;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (sign) {
        cur_l = xs.get();
        acc = acc + x;
        sign = false;
      } else {
        if (x <= acc) {
          cur_l = xs.get();
          acc = std::sub_sat(acc, x);
        } else {
          cur_l = xs.get();
          acc = 0;
        }
        sign = true;
      }
    }
  }
}

uint64_t LoopifyNumericSequences::sum_divisors_aux(uint64_t n, uint64_t d) {
  // Explicit stack for the non-tail recursion of sum_divisors_aux.
  struct _call {
    uint64_t d;
  };

  struct _after_sum_divisors_aux {
    uint64_t d;
  };

  using _frame = std::variant<_call, _after_sum_divisors_aux>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{d});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [d] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (d == 0) {
        _result = 0;
      } else {
        uint64_t d_ = d - 1;
        if ((d != 0 ? n % d : n) == UINT64_C(0)) {
          _stack.emplace_back(_after_sum_divisors_aux{d});
        }
        _stack.emplace_back(_call{d_});
      }
    } else {
      auto [d] = std::move(std::get<_after_sum_divisors_aux>(_popped));
      _stack.pop_back();
      _result = d + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericSequences::sum_divisors(uint64_t n) {
  if (n <= 1) {
    return 0;
  }
  return sum_divisors_aux(n, std::sub_sat(n, UINT64_C(1)));
}
