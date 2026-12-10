#include "loopify_nested_constructs.h"

uint64_t LoopifyNestedConstructs::multi_let(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_multi_let {
    uint64_t c;
  };

  using _frame = std::variant<_call, _after_multi_let>;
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
        uint64_t b = n_ * 2;
        uint64_t c = b + 3;
        _stack.emplace_back(_after_multi_let{c});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [c] = std::move(std::get<_after_multi_let>(_popped));
      _stack.pop_back();
      _result = c + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNestedConstructs::nested_if_fuel(uint64_t fuel, uint64_t n) {
  while (fuel != 0) {
    uint64_t fuel_ = fuel - 1;
    if (n <= 0) {
      return 0;
    }
    if (n == 1) {
      return 1;
    }
    if (n % 2 == 0) {
      if (10 < n) {
        n = n / 2;
      } else {
        n = crane::saturating_sub(n, UINT64_C(1));
      }
    } else {
      n = crane::saturating_sub(n, UINT64_C(2));
    }
    fuel = fuel_;
  }
  return 0;
}

uint64_t LoopifyNestedConstructs::nested_if(uint64_t n) {
  return nested_if_fuel(n, n);
}

uint64_t LoopifyNestedConstructs::deep_nest(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_deep_nest {};

  using _frame = std::variant<_call, _after_deep_nest>;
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
        _stack.emplace_back(_after_deep_nest{});
        _stack.emplace_back(_call{n_});
      }
    } else {
      _stack.pop_back();
      uint64_t mid = _result + 1;
      _result = mid * 2;
    }
  }
  return _result;
}

uint64_t LoopifyNestedConstructs::let_nested(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_let_nested {
    uint64_t a;
  };

  using _frame = std::variant<_call, _after_let_nested>;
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
        uint64_t a = n_ + 1;
        _stack.emplace_back(_after_let_nested{a});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [a] = std::move(std::get<_after_let_nested>(_popped));
      _stack.pop_back();
      _result = a + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNestedConstructs::mod_pattern_fuel(uint64_t fuel, uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_mod_pattern_fuel {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_mod_pattern_fuel>;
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
        if (n <= UINT64_C(1)) {
          _result = 1;
        } else {
          _stack.emplace_back(_after_mod_pattern_fuel{n});
          _stack.emplace_back(
              _call{crane::saturating_sub<uint64_t>(n, 1), fuel_});
        }
      }
    } else {
      auto [n] = std::move(std::get<_after_mod_pattern_fuel>(_popped));
      _stack.pop_back();
      uint64_t add1 = 1 + _result;
      _result = (add1 != 0 ? n % add1 : n);
    }
  }
  return _result;
}

uint64_t LoopifyNestedConstructs::mod_pattern(uint64_t n) {
  return mod_pattern_fuel(n, n);
}

std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
LoopifyNestedConstructs::tuple_constr(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_tuple_constr {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_tuple_constr>;
  std::pair<std::pair<uint64_t, uint64_t>, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = std::make_pair(std::make_pair(UINT64_C(0), UINT64_C(0)),
                                 UINT64_C(0));
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_tuple_constr{n});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [n] = std::move(std::get<_after_tuple_constr>(_popped));
      _stack.pop_back();
      auto [p, c] = std::move(_result);
      const auto &[a, b] = p;
      _result = std::make_pair(std::make_pair(a + 1, b + n), c + n * n);
    }
  }
  return _result;
}

uint64_t LoopifyNestedConstructs::alternating_ops(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_alternating_ops {
    uint64_t n;
  };

  struct _after_alternating_ops_in_false {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_alternating_ops,
                              _after_alternating_ops_in_false>;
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
        if (n % UINT64_C(2) == UINT64_C(0)) {
          _stack.emplace_back(_after_alternating_ops{n});
        } else {
          _stack.emplace_back(_after_alternating_ops_in_false{n});
        }
        _stack.emplace_back(_call{n_});
      }
    } else if (std::holds_alternative<_after_alternating_ops>(_popped)) {
      auto [n] = std::move(std::get<_after_alternating_ops>(_popped));
      _stack.pop_back();
      _result = n + _result;
    } else {
      auto [n] = std::move(std::get<_after_alternating_ops_in_false>(_popped));
      _stack.pop_back();
      _result = n * UINT64_C(2) + _result;
    }
  }
  return _result;
}

bool LoopifyNestedConstructs::chained_comp_fuel(uint64_t fuel, uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_chained_comp_fuel {
    uint64_t n;
    uint64_t fuel_;
  };

  struct _after_second_chained_comp_fuel {
    bool chained_comp_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_chained_comp_fuel,
                              _after_second_chained_comp_fuel>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = true;
      } else {
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(2)) {
          _result = true;
        } else {
          _stack.emplace_back(_after_first_chained_comp_fuel{n, fuel_});
          _stack.emplace_back(
              _call{crane::saturating_sub<uint64_t>(n, 1), fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_chained_comp_fuel>(_popped)) {
      auto [n, fuel_] =
          std::move(std::get<_after_first_chained_comp_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_chained_comp_fuel{_result});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 2), fuel_});
    } else {
      auto [chained_comp_fuel_result] =
          std::move(std::get<_after_second_chained_comp_fuel>(_popped));
      _stack.pop_back();
      _result = chained_comp_fuel_result && _result;
    }
  }
  return _result;
}

uint64_t LoopifyNestedConstructs::chained_comp(uint64_t n) {
  if (chained_comp_fuel(n * 2, n)) {
    return 1;
  }
  return 0;
}

uint64_t LoopifyNestedConstructs::compute_with_lets(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_first_compute_with_lets {
    uint64_t n_p;
  };

  struct _after_second_compute_with_lets {
    uint64_t compute_with_lets_n_;
  };

  using _frame = std::variant<_call, _after_first_compute_with_lets,
                              _after_second_compute_with_lets>;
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
          _stack.emplace_back(_after_first_compute_with_lets{n_p});
          _stack.emplace_back(_call{n_});
        }
      }
    } else if (std::holds_alternative<_after_first_compute_with_lets>(_popped)) {
      auto [n_p] = std::move(std::get<_after_first_compute_with_lets>(_popped));
      _stack.pop_back();
      uint64_t x = _result;
      _stack.emplace_back(_after_second_compute_with_lets{x});
      _stack.emplace_back(_call{n_p});
    } else {
      auto [x] = std::move(std::get<_after_second_compute_with_lets>(_popped));
      _stack.pop_back();
      uint64_t z = x + _result;
      _result = z * 2;
    }
  }
  return _result;
}

uint64_t LoopifyNestedConstructs::nested_match(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_nested_match {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_nested_match>;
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
          _stack.emplace_back(_after_nested_match{n});
          _stack.emplace_back(_call{n_p});
        }
      }
    } else {
      auto [n] = std::move(std::get<_after_nested_match>(_popped));
      _stack.pop_back();
      _result = n + _result;
    }
  }
  return _result;
}
