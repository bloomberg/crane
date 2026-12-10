#include "loopify_algorithms.h"

uint64_t LoopifyAlgorithms::len_impl(const List<uint64_t> &l) {
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[_, xs] = *c;
    ++_pending;
    cur_l = xs.get();
  }
  return _pending;
}

List<uint64_t> LoopifyAlgorithms::sieve_fuel(uint64_t fuel,
                                             const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  List<uint64_t> cur_l = l;
  while (true) {
    if (fuel == 0) {
      auto _value = cur_l;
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
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
    auto filter_multiples = [&](const List<uint64_t> &rest) -> List<uint64_t> {
      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const List<uint64_t> *rest;
      };

      struct _after_filter_multiples {
        uint64_t y;
      };

      using _frame = std::variant<_call, _after_filter_multiples>;
      List<uint64_t> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&rest});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          const List<uint64_t> &rest = *std::get<_call>(_popped).rest;
          _stack.pop_back();
          if (std::holds_alternative<List<uint64_t>::Nil>(rest.v())) {
            _result = List<uint64_t>::nil();
          } else {
            const auto &[y, ys] = std::get<List<uint64_t>::Cons>(rest.v());
            if (!((x != 0 ? y % x : y) == UINT64_C(0))) {
              _stack.emplace_back(_after_filter_multiples{y});
            }
            _stack.emplace_back(_call{ys.get()});
          }
        } else {
          auto [y] = std::move(std::get<_after_filter_multiples>(_popped));
          _stack.pop_back();
          _result = List<uint64_t>::cons(y, std::move(_result));
        }
      }
      return _result;
    };
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = filter_multiples(*xs);
    fuel = f;
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyAlgorithms::sieve(const List<uint64_t> &l) {
  return sieve_fuel(len_impl(l), l);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyAlgorithms::run_length_encode(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_run_length_encode {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_run_length_encode>;
  List<std::pair<uint64_t, uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<std::pair<uint64_t, uint64_t>>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_run_length_encode{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_run_length_encode>(_popped));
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

List<uint64_t> LoopifyAlgorithms::prefix_sums(uint64_t acc,
                                              const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    auto _cell = List<uint64_t>::Cons(acc, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
    acc = acc + x;
  }
  auto _value = List<uint64_t>::cons(acc, List<uint64_t>::nil());
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyAlgorithms::differences(const List<uint64_t> &l) {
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
    }
    const auto &[x, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(ys->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, _] = std::get<List<uint64_t>::Cons>(ys->v());
    auto _cell = List<uint64_t>::Cons(crane::saturating_sub(y, x), nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = ys.get();
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyAlgorithms::rotate_left_fuel(uint64_t fuel, uint64_t n,
                                                   const List<uint64_t> &l) {
  List<uint64_t> cur_l = l;
  while (fuel != 0) {
    if (n <= 0) {
      return cur_l;
    }
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      return List<uint64_t>::nil();
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
    cur_l = xs->app(List<uint64_t>::cons(x, List<uint64_t>::nil()));
    n = crane::saturating_sub(n, UINT64_C(1));
    --fuel;
  }
  return cur_l;
}

List<uint64_t> LoopifyAlgorithms::rotate_left(uint64_t n,
                                              const List<uint64_t> &l) {
  return rotate_left_fuel(n, n, l);
}

List<uint64_t> LoopifyAlgorithms::nub_aux(const List<uint64_t> &l,
                                          uint64_t fuel) {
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
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
    auto filter_out = [&](const List<uint64_t> &rest) -> List<uint64_t> {
      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const List<uint64_t> *rest;
      };

      struct _after_filter_out {
        uint64_t y;
      };

      using _frame = std::variant<_call, _after_filter_out>;
      List<uint64_t> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&rest});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          const List<uint64_t> &rest = *std::get<_call>(_popped).rest;
          _stack.pop_back();
          if (std::holds_alternative<List<uint64_t>::Nil>(rest.v())) {
            _result = List<uint64_t>::nil();
          } else {
            const auto &[y, ys] = std::get<List<uint64_t>::Cons>(rest.v());
            if (!(x == y)) {
              _stack.emplace_back(_after_filter_out{y});
            }
            _stack.emplace_back(_call{ys.get()});
          }
        } else {
          auto [y] = std::move(std::get<_after_filter_out>(_popped));
          _stack.pop_back();
          _result = List<uint64_t>::cons(y, std::move(_result));
        }
      }
      return _result;
    };
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    fuel = f;
    cur_l = filter_out(*xs);
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyAlgorithms::nub(const List<uint64_t> &l) {
  return nub_aux(l, len_impl(l));
}

List<uint64_t> LoopifyAlgorithms::rev_impl(List<uint64_t> acc,
                                           const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  List<uint64_t> cur_acc = std::move(acc);
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    cur_l = xs.get();
    cur_acc = List<uint64_t>::cons(x, std::move(cur_acc));
  }
  return cur_acc;
}

bool LoopifyAlgorithms::list_eq_impl(const List<uint64_t> &l1,
                                     const List<uint64_t> &l2) {
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l1->v())) {
    const auto &[x, xs] = *c;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
      return false;
    }
    const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
    if (x == y) {
      cur_l2 = ys.get();
      cur_l1 = xs.get();
    } else {
      return false;
    }
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
    return true;
  }
  return false;
}

bool LoopifyAlgorithms::is_palindrome(const List<uint64_t> &l) {
  return list_eq_impl(l, rev_impl(List<uint64_t>::nil(), l));
}

List<uint64_t> LoopifyAlgorithms::take_impl(uint64_t k,
                                            const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (k == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t m = k - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
    k = m;
  }
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifyAlgorithms::windows_aux(uint64_t n, const List<uint64_t> &l,
                               uint64_t fuel) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (fuel == 0) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[_, rest] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (len_impl(*cur_l) < n) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    auto _cell = List<List<uint64_t>>::Cons(take_impl(n, *cur_l), nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    fuel = f;
    cur_l = rest.get();
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyAlgorithms::windows(uint64_t n,
                                                const List<uint64_t> &l) {
  return windows_aux(n, l, len_impl(l) + 1);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyAlgorithms::sliding_pairs(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(ys->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, _] = std::get<List<uint64_t>::Cons>(ys->v());
    auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(std::make_pair(x, y),
                                                           nullptr);
    List<std::pair<uint64_t, uint64_t>> &_node = _write
        ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l = ys.get();
  }
  return std::move(*_root);
}

uint64_t LoopifyAlgorithms::max_prefix_sum(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_max_prefix_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_max_prefix_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_max_prefix_sum{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_max_prefix_sum>(_popped));
      _stack.pop_back();
      uint64_t rest = _result;
      uint64_t sum = x + rest;
      if (rest == 0) {
        _result = 0;
      } else if (rest < sum) {
        _result = sum;
      } else {
        _result = rest;
      }
    }
  }
  return _result;
}

uint64_t LoopifyAlgorithms::weighted_sum(uint64_t i, const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
    uint64_t i;
  };

  struct _after_weighted_sum {
    uint64_t i;
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_weighted_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, i});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      auto [_, i] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_weighted_sum{i, x});
        _stack.emplace_back(_call{xs.get(), i + 1});
      }
    } else {
      auto [i, x] = std::move(std::get<_after_weighted_sum>(_popped));
      _stack.pop_back();
      _result = i * x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyAlgorithms::step_sum(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_step_sum {
    uint64_t contribution;
  };

  using _frame = std::variant<_call, _after_step_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        uint64_t contribution;
        if (x % 2 == 0) {
          contribution = x;
        } else {
          contribution = x * 2;
        }
        _stack.emplace_back(_after_step_sum{contribution});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [contribution] = std::move(std::get<_after_step_sum>(_popped));
      _stack.pop_back();
      _result = contribution + _result;
    }
  }
  return _result;
}

uint64_t LoopifyAlgorithms::head_nat(uint64_t d, const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return d;
  }
  const auto &[h, _] = std::get<List<uint64_t>::Cons>(l.v());
  return h;
}

List<uint64_t> LoopifyAlgorithms::suffix_sums(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_suffix_sums {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_suffix_sums>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_suffix_sums{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_suffix_sums>(_popped));
      _stack.pop_back();
      List<uint64_t> rest = std::move(_result);
      _result = List<uint64_t>::cons(x + head_nat(0, rest), rest);
    }
  }
  return _result;
}
