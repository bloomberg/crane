#include "loopify_patterns.h"

uint64_t LoopifyPatterns::multi_let(uint64_t n) {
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
        uint64_t m = n - 1;
        uint64_t b = m * 2;
        uint64_t c = b + 3;
        _stack.emplace_back(_after_multi_let{c});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [c] = std::move(std::get<_after_multi_let>(_popped));
      _stack.pop_back();
      _result = c + _result;
    }
  }
  return _result;
}

uint64_t LoopifyPatterns::nested_if_fuel(uint64_t fuel, uint64_t n) {
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (n == 0) {
      return 0;
    }
    uint64_t n_ = n - 1;
    if (n_ == 0) {
      return 1;
    }
    uint64_t m = n_ - 1;
    if (n_ % 2 == 0) {
      if (10 < n_) {
        n = n_ / 2;
      } else {
        n = m;
      }
    } else {
      n = m == 0 ? 0 : crane::saturating_sub(m, UINT64_C(1));
    }
    fuel = f;
  }
  return 0;
}

uint64_t LoopifyPatterns::nested_if(uint64_t n) {
  return nested_if_fuel(1000, n);
}

uint64_t LoopifyPatterns::deep_nest(uint64_t n) {
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  uint64_t _result = 0;
  while (_pending != 0) {
    _result = 1 + (1 + (1 + _result));
    --_pending;
  }
  return _result;
}

bool LoopifyPatterns::bool_chain_fuel(uint64_t fuel, uint64_t n,
                                      uint64_t target) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_bool_chain_fuel {
    uint64_t n;
    uint64_t f;
  };

  struct _after_second_bool_chain_fuel {
    bool bool_chain_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_bool_chain_fuel,
                              _after_second_bool_chain_fuel>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = false;
      } else {
        uint64_t f = fuel - 1;
        if (n == UINT64_C(0)) {
          _result = false;
        } else if (n == target) {
          _result = true;
        } else if (n == UINT64_C(1)) {
          _result = false;
        } else {
          _stack.emplace_back(_after_first_bool_chain_fuel{n, f});
          _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 1), f});
        }
      }
    } else if (std::holds_alternative<_after_first_bool_chain_fuel>(_popped)) {
      auto [n, f] = std::move(std::get<_after_first_bool_chain_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_bool_chain_fuel{_result});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 2), f});
    } else {
      auto [bool_chain_fuel_result] =
          std::move(std::get<_after_second_bool_chain_fuel>(_popped));
      _stack.pop_back();
      _result = bool_chain_fuel_result || _result;
    }
  }
  return _result;
}

bool LoopifyPatterns::bool_chain(uint64_t n, uint64_t target) {
  return bool_chain_fuel(1000, n, target);
}

bool LoopifyPatterns::chained_comp(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_first_chained_comp {
    uint64_t m;
  };

  struct _after_second_chained_comp {
    bool chained_comp_n_;
  };

  using _frame = std::variant<_call, _after_first_chained_comp,
                              _after_second_chained_comp>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = true;
      } else {
        uint64_t n_ = n - 1;
        if (n_ == 0) {
          _result = true;
        } else {
          uint64_t m = n_ - 1;
          _stack.emplace_back(_after_first_chained_comp{m});
          _stack.emplace_back(_call{n_});
        }
      }
    } else if (std::holds_alternative<_after_first_chained_comp>(_popped)) {
      auto [m] = std::move(std::get<_after_first_chained_comp>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_chained_comp{_result});
      _stack.emplace_back(_call{m});
    } else {
      auto [chained_comp_n_] =
          std::move(std::get<_after_second_chained_comp>(_popped));
      _stack.pop_back();
      _result = chained_comp_n_ && _result;
    }
  }
  return _result;
}

std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
LoopifyPatterns::tuple_constr(uint64_t n) {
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
        uint64_t m = n - 1;
        _stack.emplace_back(_after_tuple_constr{n});
        _stack.emplace_back(_call{m});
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

std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
LoopifyPatterns::sum_prod_count(const LoopifyPatterns::list<uint64_t> &l,
                                uint64_t a_sum, uint64_t a_prod,
                                uint64_t a_count) {
  const LoopifyPatterns::list<uint64_t> *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyPatterns::list<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    ++a_count;
    a_prod = a_prod * x;
    a_sum = a_sum + x;
    cur_l = xs.get();
  }
  return std::make_pair(std::make_pair(a_sum, a_prod), a_count);
}

std::pair<LoopifyPatterns::list<uint64_t>, LoopifyPatterns::list<uint64_t>>
LoopifyPatterns::split_by_sign_aux(const LoopifyPatterns::list<uint64_t> &l,
                                   uint64_t base,
                                   const LoopifyPatterns::list<uint64_t> &pos,
                                   const LoopifyPatterns::list<uint64_t> &neg) {
  LoopifyPatterns::list<uint64_t> cur_neg = neg;
  LoopifyPatterns::list<uint64_t> cur_pos = pos;
  const LoopifyPatterns::list<uint64_t> *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyPatterns::list<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (base <= x) {
      cur_pos = list<uint64_t>::cons(x, std::move(cur_pos));
    } else {
      cur_neg = list<uint64_t>::cons(x, std::move(cur_neg));
    }
    cur_l = xs.get();
  }
  return std::make_pair(cur_pos, cur_neg);
}

std::pair<LoopifyPatterns::list<uint64_t>, LoopifyPatterns::list<uint64_t>>
LoopifyPatterns::split_by_sign(const LoopifyPatterns::list<uint64_t> &l,
                               uint64_t base) {
  return split_by_sign_aux(l, base, list<uint64_t>::nil(),
                           list<uint64_t>::nil());
}

uint64_t
LoopifyPatterns::guard_accum(uint64_t acc,
                             const LoopifyPatterns::list<uint64_t> &l) {
  const LoopifyPatterns::list<uint64_t> *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyPatterns::list<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (100 < x) {
      cur_l = xs.get();
      acc = acc * 2;
    } else if (50 < x) {
      cur_l = xs.get();
      acc = acc + x;
    } else if (0 < x) {
      cur_l = xs.get();
      ++acc;
    } else {
      cur_l = xs.get();
    }
  }
  return acc;
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::cons_computed(uint64_t n,
                               const LoopifyPatterns::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyPatterns::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyPatterns::list<uint64_t>> *_write = nullptr;
  const LoopifyPatterns::list<uint64_t> *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyPatterns::list<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    uint64_t next_n;
    if (0 < n) {
      next_n = crane::saturating_sub(n, UINT64_C(1));
    } else {
      next_n = n;
    }
    auto _cell = LoopifyPatterns::list<uint64_t>::Cons(x, nullptr);
    LoopifyPatterns::list<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyPatterns::list<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
    n = next_n;
  }
  auto _value = list<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifyPatterns::mod_pattern(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_mod_pattern {
    uint64_t n_;
  };

  using _frame = std::variant<_call, _after_mod_pattern>;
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
        if (n_ == 0) {
          _result = 1;
        } else {
          uint64_t m = n_ - 1;
          _stack.emplace_back(_after_mod_pattern{n_});
          _stack.emplace_back(_call{m});
        }
      }
    } else {
      auto [n_] = std::move(std::get<_after_mod_pattern>(_popped));
      _stack.pop_back();
      uint64_t S1 = _result + 1;
      _result = (S1 != 0 ? n_ % S1 : n_);
    }
  }
  return _result;
}

uint64_t LoopifyPatterns::alternating_ops(uint64_t n) {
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
        uint64_t m = n - 1;
        if (n % UINT64_C(2) == UINT64_C(0)) {
          _stack.emplace_back(_after_alternating_ops{n});
        } else {
          _stack.emplace_back(_after_alternating_ops_in_false{n});
        }
        _stack.emplace_back(_call{m});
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

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::replace_at(uint64_t idx, uint64_t value,
                            const LoopifyPatterns::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyPatterns::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyPatterns::list<uint64_t>> *_write = nullptr;
  const LoopifyPatterns::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] =
        std::get<LoopifyPatterns::list<uint64_t>::Cons>(cur_l->v());
    if (idx == 0) {
      auto _value = list<uint64_t>::cons(value, crane::shared_child(xs));
      (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t i = idx - 1;
    auto _cell = LoopifyPatterns::list<uint64_t>::Cons(x, nullptr);
    LoopifyPatterns::list<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyPatterns::list<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
    idx = i;
  }
  return std::move(*_root);
}

uint64_t LoopifyPatterns::nested_pattern(const LoopifyPatterns::list<
    std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPatterns::list<
        std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> *l;
  };

  struct _after_nested_pattern {
    uint64_t c;
    uint64_t a;
    uint64_t b;
  };

  using _frame = std::variant<_call, _after_nested_pattern>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPatterns::list<
          std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> &l =
          *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPatterns::list<
              std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[p, rest] = std::get<LoopifyPatterns::list<
            std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Cons>(l.v());
        const auto &[p0, c] = p;
        const auto &[a, b] = p0;
        _stack.emplace_back(_after_nested_pattern{c, a, b});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [c, a, b] = std::move(std::get<_after_nested_pattern>(_popped));
      _stack.pop_back();
      _result = a + (b + (c + _result));
    }
  }
  return _result;
}

uint64_t LoopifyPatterns::let_nested(uint64_t n) {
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
        uint64_t m = n - 1;
        uint64_t a = m + 1;
        _stack.emplace_back(_after_let_nested{a});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [a] = std::move(std::get<_after_let_nested>(_popped));
      _stack.pop_back();
      _result = a + _result;
    }
  }
  return _result;
}

uint64_t LoopifyPatterns::list_len(const LoopifyPatterns::list<uint64_t> &l) {
  std::size_t _pending = 0;
  const LoopifyPatterns::list<uint64_t> *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyPatterns::list<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[_, xs] = *c;
    ++_pending;
    cur_l = xs.get();
  }
  return _pending;
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::process_twice_fuel(uint64_t fuel,
                                    const LoopifyPatterns::list<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyPatterns::list<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_first_process_twice_fuel {
    uint64_t f;
    uint64_t x;
  };

  struct _after_second_process_twice_fuel {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_first_process_twice_fuel,
                              _after_second_process_twice_fuel>;
  LoopifyPatterns::list<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = std::move(l);
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(l.v())) {
          _result = list<uint64_t>::nil();
        } else {
          const auto &[x, xs] =
              std::get<LoopifyPatterns::list<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_first_process_twice_fuel{f, x});
          _stack.emplace_back(_call{*xs, f});
        }
      }
    } else if (std::holds_alternative<_after_first_process_twice_fuel>(_popped)) {
      auto [f, x] =
          std::move(std::get<_after_first_process_twice_fuel>(_popped));
      _stack.pop_back();
      LoopifyPatterns::list<uint64_t> first = std::move(_result);
      _stack.emplace_back(_after_second_process_twice_fuel{x});
      _stack.emplace_back(_call{std::move(first), f});
    } else {
      auto [x] = std::move(std::get<_after_second_process_twice_fuel>(_popped));
      _stack.pop_back();
      LoopifyPatterns::list<uint64_t> second = std::move(_result);
      _result = list<uint64_t>::cons(x, std::move(second));
    }
  }
  return _result;
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::process_twice(const LoopifyPatterns::list<uint64_t> &l) {
  return process_twice_fuel(100, l);
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::as_guard_fuel(uint64_t fuel,
                               const LoopifyPatterns::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyPatterns::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyPatterns::list<uint64_t>> *_write = nullptr;
  const LoopifyPatterns::list<uint64_t> *cur_l = &l;
  while (true) {
    if (fuel == 0) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] =
        std::get<LoopifyPatterns::list<uint64_t>::Cons>(cur_l->v());
    LoopifyPatterns::list<uint64_t> all =
        list<uint64_t>::cons(x, crane::shared_child(xs));
    if (3 < list_len(all)) {
      auto _cell = LoopifyPatterns::list<uint64_t>::Cons(x, nullptr);
      LoopifyPatterns::list<uint64_t> &_node = _write
          ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<LoopifyPatterns::list<uint64_t>::Cons>(_node.v_mut()).l;
    }
    cur_l = xs.get();
    fuel = f;
  }
  return std::move(*_root);
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::as_guard(const LoopifyPatterns::list<uint64_t> &l) {
  return as_guard_fuel(100, l);
}

uint64_t
LoopifyPatterns::quad_sum_pattern(const LoopifyPatterns::list<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPatterns::list<uint64_t> *l;
  };

  struct _after_quad_sum_pattern {
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t d;
  };

  using _frame = std::variant<_call, _after_quad_sum_pattern>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPatterns::list<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[a, l0] =
            std::get<LoopifyPatterns::list<uint64_t>::Cons>(l.v());
        if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
                l0->v())) {
          _result = std::move(a);
        } else {
          const auto &[b, l1] =
              std::get<LoopifyPatterns::list<uint64_t>::Cons>(l0->v());
          if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
                  l1->v())) {
            _result = a + b;
          } else {
            const auto &[c, l2] =
                std::get<LoopifyPatterns::list<uint64_t>::Cons>(l1->v());
            if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
                    l2->v())) {
              _result = a + (b + c);
            } else {
              const auto &[d, rest] =
                  std::get<LoopifyPatterns::list<uint64_t>::Cons>(l2->v());
              _stack.emplace_back(_after_quad_sum_pattern{a, b, c, d});
              _stack.emplace_back(_call{rest.get()});
            }
          }
        }
      }
    } else {
      auto [a, b, c, d] = std::move(std::get<_after_quad_sum_pattern>(_popped));
      _stack.pop_back();
      _result = a + b + (c + d + _result);
    }
  }
  return _result;
}

uint64_t
LoopifyPatterns::multi_guard(const LoopifyPatterns::list<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPatterns::list<uint64_t> *l;
  };

  struct _after_multi_guard {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_multi_guard>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPatterns::list<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyPatterns::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_multi_guard{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_multi_guard>(_popped));
      _stack.pop_back();
      uint64_t rest = _result;
      if (UINT64_C(10) < x) {
        _result = x + rest;
      } else if (UINT64_C(0) < x) {
        _result = rest;
      } else {
        _result = 1 + rest;
      }
    }
  }
  return _result;
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::append_lists(const LoopifyPatterns::list<uint64_t> &l1,
                              LoopifyPatterns::list<uint64_t> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyPatterns::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyPatterns::list<uint64_t>> *_write = nullptr;
  const LoopifyPatterns::list<uint64_t> *cur_l1 = &l1;
  while (const auto *c =
             std::get_if<LoopifyPatterns::list<uint64_t>::Cons>(&cur_l1->v())) {
    const auto &[x, xs] = *c;
    auto _cell = LoopifyPatterns::list<uint64_t>::Cons(x, nullptr);
    LoopifyPatterns::list<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyPatterns::list<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l1 = xs.get();
  }
  auto _value = std::move(l2);
  (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::double_append(const LoopifyPatterns::list<uint64_t> &l1,
                               LoopifyPatterns::list<uint64_t> l2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPatterns::list<uint64_t> *l1;
  };

  struct _after_double_append {
    uint64_t h;
  };

  using _frame = std::variant<_call, _after_double_append>;
  LoopifyPatterns::list<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPatterns::list<uint64_t> &l1 = *std::get<_call>(_popped).l1;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(l1.v())) {
        _result = l2;
      } else {
        const auto &[h, t] =
            std::get<LoopifyPatterns::list<uint64_t>::Cons>(l1.v());
        _stack.emplace_back(_after_double_append{h});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [h] = std::move(std::get<_after_double_append>(_popped));
      _stack.pop_back();
      LoopifyPatterns::list<uint64_t> rest = std::move(_result);
      _result = list<uint64_t>::cons(h, append_lists(rest, rest));
    }
  }
  return _result;
}

LoopifyPatterns::list<uint64_t> LoopifyPatterns::process_twice_alt_fuel(
    uint64_t fuel, const LoopifyPatterns::list<uint64_t> &l) {
  return process_twice_fuel(fuel, l);
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::process_twice_alt(const LoopifyPatterns::list<uint64_t> &l) {
  return process_twice_alt_fuel(100, l);
}

uint64_t LoopifyPatterns::sum_if_positive_else_double(
    const LoopifyPatterns::list<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPatterns::list<uint64_t> *l;
  };

  struct _after_sum_if_positive_else_double {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_if_positive_else_double>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPatterns::list<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyPatterns::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_sum_if_positive_else_double{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] =
          std::move(std::get<_after_sum_if_positive_else_double>(_popped));
      _stack.pop_back();
      uint64_t rest = _result;
      if (x == UINT64_C(0)) {
        _result = UINT64_C(2) * x + rest;
      } else {
        _result = x + rest;
      }
    }
  }
  return _result;
}

LoopifyPatterns::list<uint64_t>
LoopifyPatterns::merge_alternating(const LoopifyPatterns::list<uint64_t> &l1,
                                   const LoopifyPatterns::list<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyPatterns::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyPatterns::list<uint64_t>> *_write = nullptr;
  const LoopifyPatterns::list<uint64_t> *cur_l2 = &l2;
  const LoopifyPatterns::list<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
            cur_l1->v())) {
      auto _value = *cur_l2;
      (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] =
        std::get<LoopifyPatterns::list<uint64_t>::Cons>(cur_l1->v());
    if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
            cur_l2->v())) {
      auto _value = *cur_l1;
      (_write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, ys] =
        std::get<LoopifyPatterns::list<uint64_t>::Cons>(cur_l2->v());
    auto _cell = LoopifyPatterns::list<uint64_t>::Cons(
        x, std::make_shared<LoopifyPatterns::list<uint64_t>>(
               LoopifyPatterns::list<uint64_t>::Cons(y, nullptr)));
    LoopifyPatterns::list<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<LoopifyPatterns::list<uint64_t>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<LoopifyPatterns::list<uint64_t>::Cons>(
            std::get<LoopifyPatterns::list<uint64_t>::Cons>(_node.v_mut())
                .l->v_mut())
            .l;
    cur_l2 = ys.get();
    cur_l1 = xs.get();
  }
  return std::move(*_root);
}

uint64_t LoopifyPatterns::four_elem(const LoopifyPatterns::list<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPatterns::list<uint64_t> *l;
  };

  struct _after_four_elem {
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t d;
  };

  using _frame = std::variant<_call, _after_four_elem>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPatterns::list<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[a, l0] =
            std::get<LoopifyPatterns::list<uint64_t>::Cons>(l.v());
        if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
                l0->v())) {
          _result = 1;
        } else {
          const auto &[b, l1] =
              std::get<LoopifyPatterns::list<uint64_t>::Cons>(l0->v());
          if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
                  l1->v())) {
            _result = 2;
          } else {
            const auto &[c, l2] =
                std::get<LoopifyPatterns::list<uint64_t>::Cons>(l1->v());
            if (std::holds_alternative<LoopifyPatterns::list<uint64_t>::Nil>(
                    l2->v())) {
              _result = 3;
            } else {
              const auto &[d, rest] =
                  std::get<LoopifyPatterns::list<uint64_t>::Cons>(l2->v());
              _stack.emplace_back(_after_four_elem{a, b, c, d});
              _stack.emplace_back(_call{rest.get()});
            }
          }
        }
      }
    } else {
      auto [a, b, c, d] = std::move(std::get<_after_four_elem>(_popped));
      _stack.pop_back();
      _result = a + (b + (c + (d + _result)));
    }
  }
  return _result;
}
