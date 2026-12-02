#include "loopify_sequences.h"

uint64_t LoopifySequences::alternate_sum(uint64_t sign, uint64_t acc,
                                         const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return acc;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      uint64_t new_acc;
      if (sign == 1) {
        new_acc = acc + x;
      } else {
        new_acc = std::sub_sat(acc, x);
      }
      uint64_t new_sign;
      if (sign == 1) {
        new_sign = 0;
      } else {
        new_sign = 1;
      }
      cur_l = xs.get();
      acc = new_acc;
      sign = new_sign;
    }
  }
}

List<uint64_t> LoopifySequences::collatz_list_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of collatz_list_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_collatz_list_fuel {
    uint64_t n;
  };

  struct _after_collatz_list_fuel_in_false {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_collatz_list_fuel,
                              _after_collatz_list_fuel_in_false>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (n == UINT64_C(1)) {
          _result = List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
        } else if (n % UINT64_C(2) == UINT64_C(0)) {
          _stack.emplace_back(_after_collatz_list_fuel{n});
          _stack.emplace_back(_call{n / UINT64_C(2), f});
        } else {
          _stack.emplace_back(_after_collatz_list_fuel_in_false{n});
          _stack.emplace_back(_call{UINT64_C(3) * n + UINT64_C(1), f});
        }
      }
    } else if (std::holds_alternative<_after_collatz_list_fuel>(_popped)) {
      auto [n] = std::move(std::get<_after_collatz_list_fuel>(_popped));
      _stack.pop_back();
      _result = List<uint64_t>::cons(n, std::move(_result));
    } else {
      auto [n] =
          std::move(std::get<_after_collatz_list_fuel_in_false>(_popped));
      _stack.pop_back();
      _result = List<uint64_t>::cons(n, std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifySequences::collatz_list(uint64_t n) {
  return collatz_list_fuel(1000, n);
}

List<uint64_t> LoopifySequences::run_sum_aux(uint64_t acc,
                                             const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      uint64_t new_acc = acc + x;
      auto _cell = List<uint64_t>::Cons(new_acc, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      acc = new_acc;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySequences::run_sum(const List<uint64_t> &l) {
  return List<uint64_t>::cons(UINT64_C(0), run_sum_aux(0, l));
}

List<uint64_t> LoopifySequences::rotate_left_fuel(uint64_t fuel, uint64_t n,
                                                  const List<uint64_t> &l) {
  // Tail recursion as a loop.
  List<uint64_t> cur_l = l;
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (n == 0) {
      return cur_l;
    }
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      return List<uint64_t>::nil();
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
      cur_l = xs->app(List<uint64_t>::cons(x, List<uint64_t>::nil()));
      n = std::sub_sat(n, UINT64_C(1));
      fuel = f;
    }
  }
  return cur_l;
}

List<uint64_t> LoopifySequences::rotate_left(uint64_t n,
                                             const List<uint64_t> &l) {
  return rotate_left_fuel(100, n, l);
}

uint64_t LoopifySequences::sum_acc(uint64_t acc, const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return acc;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = xs.get();
      acc = acc + x;
    }
  }
}

List<uint64_t> LoopifySequences::repeat_string(const List<uint64_t> &s,
                                               uint64_t n) {
  // Explicit stack for the non-tail recursion of repeat_string.
  struct _call {
    uint64_t n;
  };

  struct _after_repeat_string {};

  using _frame = std::variant<_call, _after_repeat_string>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t m = n - 1;
        _stack.emplace_back(_after_repeat_string{});
        _stack.emplace_back(_call{m});
      }
    } else {
      _stack.pop_back();
      _result = s.app(std::move(_result));
    }
  }
  return _result;
}

List<uint64_t>
LoopifySequences::repeat_with_sep(List<uint64_t> s, const List<uint64_t> &sep,
                                  uint64_t n) {
  // Explicit stack for the non-tail recursion of repeat_with_sep.
  struct _call {
    uint64_t n;
  };

  struct _after_repeat_with_sep {};

  using _frame = std::variant<_call, _after_repeat_with_sep>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t m = n - 1;
        if (m == 0) {
          _result = s;
        } else {
          _stack.emplace_back(_after_repeat_with_sep{});
          _stack.emplace_back(_call{m});
        }
      }
    } else {
      _stack.pop_back();
      _result = s.app(sep.app(std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t>
LoopifySequences::string_chain_fuel(uint64_t fuel, const List<uint64_t> &s,
                                    uint64_t n, const List<uint64_t> &sep,
                                    List<uint64_t> end_marker) {
  // Explicit stack for the non-tail recursion of string_chain_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_string_chain_fuel {};

  using _frame = std::variant<_call, _after_string_chain_fuel>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = List<uint64_t>::nil();
        } else {
          _stack.emplace_back(_after_string_chain_fuel{});
          _stack.emplace_back(_call{std::sub_sat<uint64_t>(n, UINT64_C(1)), f});
        }
      }
    } else {
      _stack.pop_back();
      _result = s.app(sep.app(_result.app(sep.app(end_marker))));
    }
  }
  return _result;
}

List<uint64_t>
LoopifySequences::string_chain(const List<uint64_t> &s, uint64_t n,
                               const List<uint64_t> &sep,
                               List<uint64_t> end_marker) {
  return string_chain_fuel(1000, s, n, sep, std::move(end_marker));
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifySequences::split_by_sign(const List<uint64_t> &l, uint64_t base,
                                const List<uint64_t> &pos,
                                const List<uint64_t> &neg) {
  // Tail recursion as a loop.
  List<uint64_t> cur_neg = neg;
  List<uint64_t> cur_pos = pos;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return std::make_pair(cur_pos, cur_neg);
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (base <= x) {
        cur_pos = List<uint64_t>::cons(x, std::move(cur_pos));
      } else {
        cur_neg = List<uint64_t>::cons(x, std::move(cur_neg));
      }
      cur_l = xs.get();
    }
  }
}

List<uint64_t> LoopifySequences::differences(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, rest] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *rest;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        auto _cell = List<uint64_t>::Cons(std::sub_sat(y, x), nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySequences::replace_at(uint64_t idx, uint64_t value,
                                            const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (idx == 0) {
        auto _value = List<uint64_t>::cons(value, crane::shared_child(xs));
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      idx = std::sub_sat(idx, UINT64_C(1));
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySequences::cycle(uint64_t n, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of cycle.
  struct _call {
    uint64_t n;
  };

  struct _after_cycle {};

  using _frame = std::variant<_call, _after_cycle>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t m = n - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<uint64_t>::nil();
        } else {
          _stack.emplace_back(_after_cycle{});
          _stack.emplace_back(_call{m});
        }
      }
    } else {
      _stack.pop_back();
      _result = l.app(std::move(_result));
    }
  }
  return _result;
}

uint64_t LoopifySequences::first_elem(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
    return x;
  }
}

uint64_t LoopifySequences::last_elem(const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return 0;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        return x;
      } else {
        cur_l = xs.get();
      }
    }
  }
}

List<uint64_t> LoopifySequences::tail_list(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[_, xs] = std::get<List<uint64_t>::Cons>(l.v());
    return *xs;
  }
}

List<uint64_t> LoopifySequences::init_list(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

bool LoopifySequences::is_palindrome_fuel(uint64_t fuel,
                                          const List<uint64_t> &s) {
  // Tail recursion as a loop.
  List<uint64_t> cur_s = s;
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    uint64_t n = cur_s.length();
    if (n == 0) {
      return true;
    }
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return true;
    }
    if (first_elem(cur_s) == last_elem(cur_s)) {
      cur_s = init_list(tail_list(cur_s));
      fuel = f;
    } else {
      return false;
    }
  }
  return true;
}

bool LoopifySequences::is_palindrome(const List<uint64_t> &s) {
  return is_palindrome_fuel(1000, s);
}

List<List<uint64_t>>
LoopifySequences::string_subsequences(const List<uint64_t> &s) {
  // Explicit stack for the non-tail recursion of string_subsequences.
  struct _call {
    const List<uint64_t> *s;
  };

  struct _after_string_subsequences {
    uint64_t c;
  };

  using _frame = std::variant<_call, _after_string_subsequences>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&s});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [s_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &s = *s_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(s.v())) {
        _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                             List<List<uint64_t>>::nil());
      } else {
        const auto &[c, rest] = std::get<List<uint64_t>::Cons>(s.v());
        _stack.emplace_back(_after_string_subsequences{c});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [c] = std::move(std::get<_after_string_subsequences>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> sub_rest = std::move(_result);
      auto map_prepend_c =
          [&](const List<List<uint64_t>> &lsts) -> List<List<uint64_t>> {
            // Explicit stack for the non-tail recursion of map_prepend_c.
            struct _call {
              const List<List<uint64_t>> *lsts;
            };

            struct _after_map_prepend_c {
              List<uint64_t> lst;
            };

            using _frame = std::variant<_call, _after_map_prepend_c>;
            List<List<uint64_t>> _result{};
            crane::small_vector<_frame> _stack;
            _stack.emplace_back(_call{&lsts});
            while (!_stack.empty()) {
              _frame &_popped = _stack.back();
              if (std::holds_alternative<_call>(_popped)) {
                auto [lsts_ptr] = std::move(std::get<_call>(_popped));
                _stack.pop_back();
                const List<List<uint64_t>> &lsts = *lsts_ptr;
                if (std::holds_alternative<List<List<uint64_t>>::Nil>(lsts.v())) {
                  _result = List<List<uint64_t>>::nil();
                } else {
                  const auto &[lst, lsts_] =
                      std::get<List<List<uint64_t>>::Cons>(lsts.v());
                  _stack.emplace_back(_after_map_prepend_c{lst});
                  _stack.emplace_back(_call{lsts_.get()});
                }
              } else {
                auto [lst] = std::move(std::get<_after_map_prepend_c>(_popped));
                _stack.pop_back();
                _result = List<List<uint64_t>>::cons(
                    List<uint64_t>::cons(c, std::move(lst)),
                    std::move(_result));
              }
            }
            return _result;
          };
      _result = sub_rest.app(map_prepend_c(sub_rest));
    }
  }
  return _result;
}

List<uint64_t>
LoopifySequences::run_length_groups_aux(uint64_t prev, uint64_t count,
                                        const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      if (count == 0) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _value = List<uint64_t>::cons(count, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (prev == x) {
        cur_l = xs.get();
        ++count;
        prev = x;
        continue;
      }
      if (count == 0) {
        cur_l = xs.get();
        count = 1;
        prev = x;
        continue;
      }
      auto _cell = List<uint64_t>::Cons(count, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      count = 1;
      prev = x;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySequences::run_length_groups(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
    return run_length_groups_aux(x, 1, *xs);
  }
}

bool LoopifySequences::is_prefix_of(const List<uint64_t> &l1,
                                    const List<uint64_t> &l2) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      return true;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
        return false;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
        if (x == y) {
          cur_l2 = ys.get();
          cur_l1 = xs.get();
        } else {
          return false;
        }
      }
    }
  }
}

List<uint64_t> LoopifySequences::lis(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *ys;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = *cur_l;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x < y) {
          auto _cell = List<uint64_t>::Cons(x, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l = ys.get();
          continue;
        }
        cur_l = ys.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

bool LoopifySequences::elem(uint64_t x, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of elem.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_elem {
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_elem>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = false;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_elem{y});
        _stack.emplace_back(_call{ys.get()});
      }
    } else {
      auto [y] = std::move(std::get<_after_elem>(_popped));
      _stack.pop_back();
      _result = x == y || _result;
    }
  }
  return _result;
}

List<uint64_t> LoopifySequences::filter_ne(uint64_t x,
                                           const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        cur_l = ys.get();
        continue;
      }
      auto _cell = List<uint64_t>::Cons(y, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = ys.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySequences::nub_fuel(uint64_t fuel,
                                          const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  List<uint64_t> cur_l = l;
  while (true) {
    if (fuel == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = filter_ne(x, *xs);
      fuel = f;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySequences::nub(const List<uint64_t> &l) {
  return nub_fuel(l.length(), l);
}

List<List<uint64_t>> LoopifySequences::group_fuel(uint64_t fuel,
                                                  const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of group_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t fuel;
  };

  struct _after_group_fuel {
    uint64_t x;
  };

  struct _after_group_fuel_in_false {
    uint64_t x;
  };

  using _frame =
      std::variant<_call, _after_group_fuel, _after_group_fuel_in_false>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (fuel == 0) {
        _result = List<List<uint64_t>>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<List<uint64_t>>::nil();
        } else {
          const auto &[x, ys] = std::get<List<uint64_t>::Cons>(l.v());
          auto &&_sv0 = *ys;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
            _result = List<List<uint64_t>>::cons(
                List<uint64_t>::cons(x, List<uint64_t>::nil()),
                List<List<uint64_t>>::nil());
          } else {
            const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
            if (x == y) {
              _stack.emplace_back(_after_group_fuel{x});
            } else {
              _stack.emplace_back(_after_group_fuel_in_false{x});
            }
            _stack.emplace_back(_call{ys.get(), f});
          }
        }
      }
    } else if (std::holds_alternative<_after_group_fuel>(_popped)) {
      auto [x] = std::move(std::get<_after_group_fuel>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> _tmp1 = std::move(_result);
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(_tmp1.v_mut())) {
        _result = List<List<uint64_t>>::cons(
            List<uint64_t>::cons(x, List<uint64_t>::nil()),
            List<List<uint64_t>>::nil());
      } else {
        auto &[g, gs] = std::get<List<List<uint64_t>>::Cons>(_tmp1.v_mut());
        _result = List<List<uint64_t>>::cons(
            List<uint64_t>::cons(x, std::move(g)), crane::shared_child(gs));
      }
    } else {
      auto [x] = std::move(std::get<_after_group_fuel_in_false>(_popped));
      _stack.pop_back();
      _result = List<List<uint64_t>>::cons(
          List<uint64_t>::cons(x, List<uint64_t>::nil()), std::move(_result));
    }
  }
  return _result;
}

List<List<uint64_t>> LoopifySequences::group(const List<uint64_t> &l) {
  return group_fuel(l.length(), l);
}

uint64_t LoopifySequences::head_or(uint64_t default_, const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return default_;
  } else {
    const auto &[h, _] = std::get<List<uint64_t>::Cons>(l.v());
    return h;
  }
}

List<uint64_t> LoopifySequences::remove_if_sum_even(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      uint64_t next = head_or(0, *xs);
      if ((x + next) % 2 == 0) {
        cur_l = xs.get();
        continue;
      }
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifySequences::run_length_encode_fuel(uint64_t fuel,
                                         const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of run_length_encode_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t fuel;
  };

  struct _after_run_length_encode_fuel {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_run_length_encode_fuel>;
  List<std::pair<uint64_t, uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (fuel == 0) {
        _result = List<std::pair<uint64_t, uint64_t>>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<std::pair<uint64_t, uint64_t>>::nil();
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          auto &&_sv = *xs;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
            _result = List<std::pair<uint64_t, uint64_t>>::cons(
                std::make_pair(x, UINT64_C(1)),
                List<std::pair<uint64_t, uint64_t>>::nil());
          } else {
            _stack.emplace_back(_after_run_length_encode_fuel{x});
            _stack.emplace_back(_call{xs.get(), f});
          }
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_run_length_encode_fuel>(_popped));
      _stack.pop_back();
      List<std::pair<uint64_t, uint64_t>> _tmp1 = std::move(_result);
      if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
              _tmp1.v_mut())) {
        _result = List<std::pair<uint64_t, uint64_t>>::cons(
            std::make_pair(x, UINT64_C(1)),
            List<std::pair<uint64_t, uint64_t>>::nil());
      } else {
        auto &[p, rest] =
            std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_tmp1.v_mut());
        auto [y, n] = std::move(p);
        if (x == y) {
          _result = List<std::pair<uint64_t, uint64_t>>::cons(
              std::make_pair(y, n + 1), crane::shared_child(rest));
        } else {
          _result = List<std::pair<uint64_t, uint64_t>>::cons(
              std::make_pair(x, UINT64_C(1)),
              List<std::pair<uint64_t, uint64_t>>::cons(
                  std::make_pair(y, n), crane::shared_child(rest)));
        }
      }
    }
  }
  return _result;
}

List<std::pair<uint64_t, uint64_t>>
LoopifySequences::run_length_encode(const List<uint64_t> &l) {
  return run_length_encode_fuel(l.length(), l);
}

List<uint64_t> LoopifySequences::between(uint64_t lo, uint64_t hi,
                                         const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (lo <= x && x <= hi) {
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}
