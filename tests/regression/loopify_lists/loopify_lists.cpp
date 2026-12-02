#include "loopify_lists.h"

LoopifyLists::list<uint64_t> LoopifyLists::range(uint64_t start,
                                                 uint64_t count0) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  while (count0 != 0) {
    auto _cell = LoopifyLists::list<uint64_t>::Cons(start, nullptr);
    LoopifyLists::list<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
    --count0;
    ++start;
    continue;
  }
  auto _value = list<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifyLists::step_sum(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of step_sum.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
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
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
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

uint64_t LoopifyLists::sum_abs(const LoopifyLists::list<uint64_t> &l,
                               uint64_t base) {
  // Explicit stack for the non-tail recursion of sum_abs.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_sum_abs {
    uint64_t abs_val;
  };

  using _frame = std::variant<_call, _after_sum_abs>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        uint64_t abs_val;
        if (base <= x) {
          abs_val = std::sub_sat(x, base);
        } else {
          abs_val = std::sub_sat(base, x);
        }
        _stack.emplace_back(_after_sum_abs{abs_val});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [abs_val] = std::move(std::get<_after_sum_abs>(_popped));
      _stack.pop_back();
      _result = abs_val + _result;
    }
  }
  return _result;
}

uint64_t LoopifyLists::four_elem(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of four_elem.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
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
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[a, l0] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        auto &&_sv0 = *l0;
        if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv0.v())) {
          _result = 1;
        } else {
          const auto &[b, l1] =
              std::get<LoopifyLists::list<uint64_t>::Cons>(_sv0.v());
          auto &&_sv1 = *l1;
          if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(
                  _sv1.v())) {
            _result = 2;
          } else {
            const auto &[c, l2] =
                std::get<LoopifyLists::list<uint64_t>::Cons>(_sv1.v());
            auto &&_sv2 = *l2;
            if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(
                    _sv2.v())) {
              _result = 3;
            } else {
              const auto &[d, rest] =
                  std::get<LoopifyLists::list<uint64_t>::Cons>(_sv2.v());
              _stack.emplace_back(_after_four_elem{a, b, c, d});
              _stack.emplace_back(_call{rest.get()});
            }
          }
        }
      }
    } else {
      auto [a, b, c, d] = std::move(std::get<_after_four_elem>(_popped));
      _stack.pop_back();
      _result = a + b + (c + d + _result);
    }
  }
  return _result;
}

LoopifyLists::list<uint64_t>
LoopifyLists::between(uint64_t lo, uint64_t hi,
                      const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (lo <= x && x <= hi) {
        auto _cell = LoopifyLists::list<uint64_t>::Cons(x, nullptr);
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyLists::categorize(uint64_t k,
                                  const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of categorize.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_categorize {
    uint64_t score;
  };

  using _frame = std::variant<_call, _after_categorize>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        uint64_t score;
        if (k < x) {
          score = 3;
        } else if (x == k) {
          score = 2;
        } else {
          score = 1;
        }
        _stack.emplace_back(_after_categorize{score});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [score] = std::move(std::get<_after_categorize>(_popped));
      _stack.pop_back();
      _result = score + _result;
    }
  }
  return _result;
}

uint64_t LoopifyLists::max_prefix_sum(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of max_prefix_sum.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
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
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_max_prefix_sum{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_max_prefix_sum>(_popped));
      _stack.pop_back();
      uint64_t rest = _result;
      uint64_t sum = x + rest;
      if (0 <= sum) {
        _result = sum;
      } else {
        _result = 0;
      }
    }
  }
  return _result;
}

LoopifyLists::list<uint64_t>
LoopifyLists::pairwise_sum(const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, l0] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *l0;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv0.v())) {
        auto _value = list<uint64_t>::nil();
        (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, rest] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(_sv0.v());
        auto _cell = LoopifyLists::list<uint64_t>::Cons(x + y, nullptr);
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyLists::weighted_sum(uint64_t i,
                                    const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of weighted_sum.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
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
      auto [l_ptr, i] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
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

LoopifyLists::list<uint64_t>
LoopifyLists::prefix_sums(uint64_t acc, const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::cons(acc, list<uint64_t>::nil());
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto _cell = LoopifyLists::list<uint64_t>::Cons(acc, nullptr);
      LoopifyLists::list<uint64_t> &_node =
          _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      acc = acc + x;
      continue;
    }
  }
  return std::move(*_root);
}

LoopifyLists::list<uint64_t>
LoopifyLists::uniq_sorted(const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv0.v())) {
        auto _value = list<uint64_t>::cons(x, list<uint64_t>::nil());
        (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(_sv0.v());
        if (x == y) {
          cur_l = xs.get();
          continue;
        }
        auto _cell = LoopifyLists::list<uint64_t>::Cons(x, nullptr);
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

LoopifyLists::list<uint64_t>
LoopifyLists::take_n(uint64_t n, const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (n == 0) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t m = n - 1;
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto _cell = LoopifyLists::list<uint64_t>::Cons(x, nullptr);
      LoopifyLists::list<uint64_t> &_node =
          _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      n = m;
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyLists::len_list(const LoopifyLists::list<uint64_t> &l) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[_, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      ++_pending;
      cur_l = xs.get();
    }
  }
}

LoopifyLists::list<LoopifyLists::list<uint64_t>>
LoopifyLists::windows_aux(uint64_t fuel, uint64_t n,
                          const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<LoopifyLists::list<uint64_t>>> _root{};
  std::shared_ptr<LoopifyLists::list<LoopifyLists::list<uint64_t>>> *_write =
      nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (fuel == 0) {
      auto _value = list<LoopifyLists::list<uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<
                      LoopifyLists::list<LoopifyLists::list<uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<LoopifyLists::list<uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<
                      LoopifyLists::list<LoopifyLists::list<uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[_, rest] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (len_list(*cur_l) < n) {
        auto _value = list<LoopifyLists::list<uint64_t>>::nil();
        (_write ? *(*_write = std::make_shared<
                        LoopifyLists::list<LoopifyLists::list<uint64_t>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      LoopifyLists::list<uint64_t> window = take_n(n, *cur_l);
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(window.v())) {
        auto _value = list<LoopifyLists::list<uint64_t>>::nil();
        (_write ? *(*_write = std::make_shared<
                        LoopifyLists::list<LoopifyLists::list<uint64_t>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _cell = LoopifyLists::list<LoopifyLists::list<uint64_t>>::Cons(
            window, nullptr);
        LoopifyLists::list<LoopifyLists::list<uint64_t>> &_node =
            _write ? *(*_write = std::make_shared<
                           LoopifyLists::list<LoopifyLists::list<uint64_t>>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<LoopifyLists::list<LoopifyLists::list<uint64_t>>::Cons>(
                _node.v_mut())
                .l;
        cur_l = rest.get();
        fuel = f;
        continue;
      }
    }
  }
  return std::move(*_root);
}

LoopifyLists::list<LoopifyLists::list<uint64_t>>
LoopifyLists::windows(uint64_t n, const LoopifyLists::list<uint64_t> &l) {
  return windows_aux(len_list(l) + 1, n, l);
}

bool LoopifyLists::is_prefix_of(const LoopifyLists::list<uint64_t> &l1,
                                const LoopifyLists::list<uint64_t> &l2) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l2 = &l2;
  const LoopifyLists::list<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l1->v())) {
      return true;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l2->v())) {
        return false;
      } else {
        const auto &[y, ys] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l2->v());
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

LoopifyLists::list<uint64_t> LoopifyLists::lookup_all(
    uint64_t key, const LoopifyLists::list<std::pair<uint64_t, uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[p, rest] =
          std::get<LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Cons>(
              cur_l->v());
      const auto &[k, v] = p;
      if (k == key) {
        auto _cell = LoopifyLists::list<uint64_t>::Cons(v, nullptr);
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = rest.get();
        continue;
      }
      cur_l = rest.get();
      continue;
    }
  }
  return std::move(*_root);
}

bool LoopifyLists::member(uint64_t x, const LoopifyLists::list<uint64_t> &l) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      return false;
    } else {
      const auto &[y, ys] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        return true;
      }
      cur_l = ys.get();
    }
  }
}

uint64_t LoopifyLists::product(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of product.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_product {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_product>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 1;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_product{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_product>(_popped));
      _stack.pop_back();
      _result = x * _result;
    }
  }
  return _result;
}

uint64_t LoopifyLists::sum_list(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_list.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_sum_list {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_list>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_sum_list{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_list>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

LoopifyLists::list<uint64_t> LoopifyLists::flatten_nested_fuel(
    uint64_t fuel, const LoopifyLists::list<LoopifyLists::list<uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  LoopifyLists::list<LoopifyLists::list<uint64_t>> cur_l = l;
  while (true) {
    if (fuel == 0) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<
            LoopifyLists::list<LoopifyLists::list<uint64_t>>::Nil>(cur_l.v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l0, rest] =
          std::get<LoopifyLists::list<LoopifyLists::list<uint64_t>>::Cons>(
              cur_l.v());
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l0.v())) {
        cur_l = LoopifyLists::list<LoopifyLists::list<uint64_t>>(*rest);
        fuel = f;
        continue;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l0.v());
        auto _cell = LoopifyLists::list<uint64_t>::Cons(x, nullptr);
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = list<LoopifyLists::list<uint64_t>>::cons(
            *xs, crane::shared_child(rest));
        fuel = f;
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyLists::sum_list_lengths(
    const LoopifyLists::list<LoopifyLists::list<uint64_t>> &l) {
  // Explicit stack for the non-tail recursion of sum_list_lengths.
  struct _call {
    const LoopifyLists::list<LoopifyLists::list<uint64_t>> *l;
  };

  struct _after_sum_list_lengths {
    LoopifyLists::list<uint64_t> xs;
  };

  using _frame = std::variant<_call, _after_sum_list_lengths>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<LoopifyLists::list<uint64_t>> &l = *l_ptr;
      if (std::holds_alternative<
              LoopifyLists::list<LoopifyLists::list<uint64_t>>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[xs, xss] =
            std::get<LoopifyLists::list<LoopifyLists::list<uint64_t>>::Cons>(
                l.v());
        _stack.emplace_back(_after_sum_list_lengths{xs});
        _stack.emplace_back(_call{xss.get()});
      }
    } else {
      auto [xs] = std::move(std::get<_after_sum_list_lengths>(_popped));
      _stack.pop_back();
      _result = len_list(xs) + _result;
    }
  }
  return _result;
}

LoopifyLists::list<uint64_t> LoopifyLists::flatten_nested(
    const LoopifyLists::list<LoopifyLists::list<uint64_t>> &l) {
  return flatten_nested_fuel(sum_list_lengths(l) + 1, l);
}

LoopifyLists::list<uint64_t>
LoopifyLists::compress(const LoopifyLists::list<uint64_t> &l) {
  return uniq_sorted(l);
}

LoopifyLists::list<std::pair<uint64_t, uint64_t>>
LoopifyLists::group_pairs(const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<LoopifyLists::list<std::pair<uint64_t, uint64_t>>> *_write =
      nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<
                      LoopifyLists::list<std::pair<uint64_t, uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, l0] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *l0;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv0.v())) {
        auto _value = list<std::pair<uint64_t, uint64_t>>::nil();
        (_write ? *(*_write = std::make_shared<
                        LoopifyLists::list<std::pair<uint64_t, uint64_t>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, rest] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(_sv0.v());
        auto _cell = LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(x, y), nullptr);
        LoopifyLists::list<std::pair<uint64_t, uint64_t>> &_node =
            _write ? *(*_write = std::make_shared<
                           LoopifyLists::list<std::pair<uint64_t, uint64_t>>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Cons>(
                _node.v_mut())
                .l;
        cur_l = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

std::pair<LoopifyLists::list<uint64_t>, LoopifyLists::list<uint64_t>>
LoopifyLists::swizzle(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of swizzle.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_swizzle {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_swizzle>;
  std::pair<LoopifyLists::list<uint64_t>,
            LoopifyLists::list<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil());
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_swizzle{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_swizzle>(_popped));
      _stack.pop_back();
      auto [odds, evens] = std::move(_result);
      _result = std::make_pair(list<uint64_t>::cons(x, std::move(evens)),
                               std::move(odds));
    }
  }
  return _result;
}

uint64_t
LoopifyLists::index_of_aux(uint64_t x, const LoopifyLists::list<uint64_t> &l,
                           uint64_t i) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      return 0;
    } else {
      const auto &[y, ys] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        return i;
      }
      ++i;
      cur_l = ys.get();
    }
  }
}

uint64_t LoopifyLists::index_of(uint64_t x,
                                const LoopifyLists::list<uint64_t> &l) {
  return index_of_aux(x, l, 0);
}

LoopifyLists::list<uint64_t>
LoopifyLists::interleave(const LoopifyLists::list<uint64_t> &l1,
                         const LoopifyLists::list<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l2 = &l2;
  const LoopifyLists::list<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = *cur_l2;
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l2->v())) {
        auto _value = *cur_l1;
        (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l2->v());
        auto _cell = LoopifyLists::list<uint64_t>::Cons(
            x, std::make_shared<LoopifyLists::list<uint64_t>>(
                   LoopifyLists::list<uint64_t>::Cons(y, nullptr)));
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<LoopifyLists::list<uint64_t>::Cons>(std::get<
                LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l->v_mut())
                .l;
        cur_l2 = ys.get();
        cur_l1 = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyLists::lookup(
    uint64_t key, const LoopifyLists::list<std::pair<uint64_t, uint64_t>> &l) {
  // Tail recursion as a loop.
  const LoopifyLists::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Nil>(cur_l->v())) {
      return 0;
    } else {
      const auto &[p, rest] =
          std::get<LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Cons>(
              cur_l->v());
      const auto &[k, v] = p;
      if (k == key) {
        return v;
      }
      cur_l = rest.get();
    }
  }
}

LoopifyLists::list<LoopifyLists::list<uint64_t>>
LoopifyLists::group_fuel(uint64_t fuel, const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of group_fuel.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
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
  LoopifyLists::list<LoopifyLists::list<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (fuel == 0) {
        _result = list<LoopifyLists::list<uint64_t>>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
          _result = list<LoopifyLists::list<uint64_t>>::nil();
        } else {
          const auto &[x, ys] =
              std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
          auto &&_sv0 = *ys;
          if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(
                  _sv0.v())) {
            _result = list<LoopifyLists::list<uint64_t>>::cons(
                list<uint64_t>::cons(x, list<uint64_t>::nil()),
                list<LoopifyLists::list<uint64_t>>::nil());
          } else {
            const auto &[y, _] =
                std::get<LoopifyLists::list<uint64_t>::Cons>(_sv0.v());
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
      LoopifyLists::list<LoopifyLists::list<uint64_t>> _tmp1 =
          std::move(_result);
      if (std::holds_alternative<
              LoopifyLists::list<LoopifyLists::list<uint64_t>>::Nil>(
              _tmp1.v_mut())) {
        _result = list<LoopifyLists::list<uint64_t>>::cons(
            list<uint64_t>::cons(x, list<uint64_t>::nil()),
            list<LoopifyLists::list<uint64_t>>::nil());
      } else {
        auto &[g, gs] =
            std::get<LoopifyLists::list<LoopifyLists::list<uint64_t>>::Cons>(
                _tmp1.v_mut());
        _result = list<LoopifyLists::list<uint64_t>>::cons(
            list<uint64_t>::cons(x, std::move(g)), crane::shared_child(gs));
      }
    } else {
      auto [x] = std::move(std::get<_after_group_fuel_in_false>(_popped));
      _stack.pop_back();
      _result = list<LoopifyLists::list<uint64_t>>::cons(
          list<uint64_t>::cons(x, list<uint64_t>::nil()), std::move(_result));
    }
  }
  return _result;
}

LoopifyLists::list<LoopifyLists::list<uint64_t>>
LoopifyLists::group(const LoopifyLists::list<uint64_t> &l) {
  return group_fuel(len_list(l) + 1, l);
}

LoopifyLists::list<uint64_t>
LoopifyLists::rev_helper(LoopifyLists::list<uint64_t> acc,
                         const LoopifyLists::list<uint64_t> &l) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  LoopifyLists::list<uint64_t> cur_acc = std::move(acc);
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      return cur_acc;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      cur_l = xs.get();
      cur_acc = list<uint64_t>::cons(x, std::move(cur_acc));
    }
  }
}

LoopifyLists::list<uint64_t>
LoopifyLists::reverse_insert(uint64_t x,
                             const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of reverse_insert.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_reverse_insert {
    uint64_t h;
  };

  using _frame = std::variant<_call, _after_reverse_insert>;
  LoopifyLists::list<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = list<uint64_t>::cons(x, list<uint64_t>::nil());
      } else {
        const auto &[h, t] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_reverse_insert{h});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [h] = std::move(std::get<_after_reverse_insert>(_popped));
      _stack.pop_back();
      _result = rev_helper(list<uint64_t>::nil(),
                           list<uint64_t>::cons(h, std::move(_result)));
    }
  }
  return _result;
}

LoopifyLists::list<uint64_t>
LoopifyLists::app_helper(const LoopifyLists::list<uint64_t> &l1,
                         LoopifyLists::list<uint64_t> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = std::move(l2);
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l1->v());
      auto _cell = LoopifyLists::list<uint64_t>::Cons(x, nullptr);
      LoopifyLists::list<uint64_t> &_node =
          _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l1 = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

LoopifyLists::list<uint64_t>
LoopifyLists::double_append(const LoopifyLists::list<uint64_t> &l1,
                            LoopifyLists::list<uint64_t> l2) {
  // Explicit stack for the non-tail recursion of double_append.
  struct _call {
    const LoopifyLists::list<uint64_t> *l1;
  };

  struct _after_double_append {
    uint64_t h;
  };

  using _frame = std::variant<_call, _after_double_append>;
  LoopifyLists::list<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l1_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l1 = *l1_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l1.v())) {
        _result = l2;
      } else {
        const auto &[h, t] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l1.v());
        _stack.emplace_back(_after_double_append{h});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [h] = std::move(std::get<_after_double_append>(_popped));
      _stack.pop_back();
      LoopifyLists::list<uint64_t> rest = std::move(_result);
      _result = list<uint64_t>::cons(h, app_helper(rest, rest));
    }
  }
  return _result;
}

LoopifyLists::list<uint64_t>
LoopifyLists::remove_if_sum_even(const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv0.v())) {
        auto _value = list<uint64_t>::cons(x, list<uint64_t>::nil());
        (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[h, _] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(_sv0.v());
        if ((x + h) % 2 == 0) {
          cur_l = xs.get();
          continue;
        }
        auto _cell = LoopifyLists::list<uint64_t>::Cons(x, nullptr);
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

std::pair<LoopifyLists::list<uint64_t>, LoopifyLists::list<uint64_t>>
LoopifyLists::split_at(uint64_t n, const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of split_at.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
    uint64_t n;
  };

  struct _after_split_at {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_split_at>;
  std::pair<LoopifyLists::list<uint64_t>,
            LoopifyLists::list<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil());
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        if (n == UINT64_C(0)) {
          _result = std::make_pair(list<uint64_t>::nil(), l);
        } else {
          _stack.emplace_back(_after_split_at{x});
          _stack.emplace_back(
              _call{xs.get(), std::sub_sat<uint64_t>(n, UINT64_C(1))});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_split_at>(_popped));
      _stack.pop_back();
      auto [a, b] = std::move(_result);
      _result =
          std::make_pair(list<uint64_t>::cons(x, std::move(a)), std::move(b));
    }
  }
  return _result;
}

std::pair<LoopifyLists::list<uint64_t>, LoopifyLists::list<uint64_t>>
LoopifyLists::unzip(const LoopifyLists::list<std::pair<uint64_t,
                                                       uint64_t>> &l) {
  // Explicit stack for the non-tail recursion of unzip.
  struct _call {
    const LoopifyLists::list<std::pair<uint64_t, uint64_t>> *l;
  };

  struct _after_unzip {
    uint64_t a;
    uint64_t b;
  };

  using _frame = std::variant<_call, _after_unzip>;
  std::pair<LoopifyLists::list<uint64_t>,
            LoopifyLists::list<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<std::pair<uint64_t, uint64_t>> &l = *l_ptr;
      if (std::holds_alternative<
              LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Nil>(l.v())) {
        _result = std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil());
      } else {
        const auto &[p, rest] =
            std::get<LoopifyLists::list<std::pair<uint64_t, uint64_t>>::Cons>(
                l.v());
        const auto &[a, b] = p;
        _stack.emplace_back(_after_unzip{a, b});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [a, b] = std::move(std::get<_after_unzip>(_popped));
      _stack.pop_back();
      auto [xs, ys] = std::move(_result);
      _result = std::make_pair(list<uint64_t>::cons(a, std::move(xs)),
                               list<uint64_t>::cons(b, std::move(ys)));
    }
  }
  return _result;
}

uint64_t LoopifyLists::nth(uint64_t n, const LoopifyLists::list<uint64_t> &l,
                           uint64_t default_) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      return default_;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (n == 0) {
        return x;
      }
      cur_l = xs.get();
      n = std::sub_sat(n, UINT64_C(1));
    }
  }
}

uint64_t LoopifyLists::last(const LoopifyLists::list<uint64_t> &l,
                            uint64_t default_) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      return default_;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto &&_sv = *xs;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv.v())) {
        return x;
      } else {
        cur_l = xs.get();
      }
    }
  }
}

LoopifyLists::list<uint64_t>
LoopifyLists::drop(uint64_t n, const LoopifyLists::list<uint64_t> &l) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      return list<uint64_t>::nil();
    } else {
      const auto &[_, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (n == 0) {
        return *cur_l;
      }
      cur_l = xs.get();
      n = std::sub_sat(n, UINT64_C(1));
    }
  }
}

LoopifyLists::list<uint64_t>
LoopifyLists::init(const LoopifyLists::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyLists::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyLists::list<uint64_t>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      auto &&_sv = *xs;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv.v())) {
        auto _value = list<uint64_t>::nil();
        (_write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _cell = LoopifyLists::list<uint64_t>::Cons(x, nullptr);
        LoopifyLists::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyLists::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyLists::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyLists::count(uint64_t x,
                             const LoopifyLists::list<uint64_t> &l) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[y, ys] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        ++_pending;
      }
      cur_l = ys.get();
    }
  }
}

uint64_t LoopifyLists::maximum(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of maximum.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_maximum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_maximum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv.v())) {
          _result = std::move(x);
        } else {
          _stack.emplace_back(_after_maximum{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_maximum>(_popped));
      _stack.pop_back();
      uint64_t max_rest = _result;
      if (max_rest <= x) {
        _result = x;
      } else {
        _result = max_rest;
      }
    }
  }
  return _result;
}

std::pair<uint64_t, uint64_t>
LoopifyLists::minmax(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of minmax.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_minmax {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_minmax>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv.v())) {
          _result = std::make_pair(x, x);
        } else {
          _stack.emplace_back(_after_minmax{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_minmax>(_popped));
      _stack.pop_back();
      auto [lo, hi] = std::move(_result);
      _result = std::make_pair(x <= lo ? x : lo, hi <= x ? x : hi);
    }
  }
  return _result;
}

LoopifyLists::list<uint64_t>
LoopifyLists::rotate_left_fuel(uint64_t fuel, uint64_t n,
                               const LoopifyLists::list<uint64_t> &l) {
  // Tail recursion as a loop.
  LoopifyLists::list<uint64_t> cur_l = l;
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (n == 0) {
      return cur_l;
    }
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l.v())) {
      return list<uint64_t>::nil();
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l.v());
      cur_l = app_helper(*xs, list<uint64_t>::cons(x, list<uint64_t>::nil()));
      n = std::sub_sat(n, UINT64_C(1));
      fuel = f;
    }
  }
  return cur_l;
}

LoopifyLists::list<uint64_t>
LoopifyLists::rotate_left(uint64_t n, const LoopifyLists::list<uint64_t> &l) {
  return rotate_left_fuel(n + 1, n, l);
}

LoopifyLists::list<uint64_t> LoopifyLists::intercalate(
    const LoopifyLists::list<uint64_t> &sep,
    const LoopifyLists::list<LoopifyLists::list<uint64_t>> &lists) {
  // Explicit stack for the non-tail recursion of intercalate.
  struct _call {
    const LoopifyLists::list<LoopifyLists::list<uint64_t>> *lists;
  };

  struct _after_intercalate {
    LoopifyLists::list<uint64_t> x;
  };

  using _frame = std::variant<_call, _after_intercalate>;
  LoopifyLists::list<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&lists});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [lists_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<LoopifyLists::list<uint64_t>> &lists =
          *lists_ptr;
      if (std::holds_alternative<
              LoopifyLists::list<LoopifyLists::list<uint64_t>>::Nil>(lists.v())) {
        _result = list<uint64_t>::nil();
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<LoopifyLists::list<uint64_t>>::Cons>(
                lists.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<
                LoopifyLists::list<LoopifyLists::list<uint64_t>>::Nil>(_sv.v())) {
          _result = std::move(x);
        } else {
          _stack.emplace_back(_after_intercalate{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_intercalate>(_popped));
      _stack.pop_back();
      _result = app_helper(x, app_helper(sep, std::move(_result)));
    }
  }
  return _result;
}

std::pair<uint64_t, uint64_t>
LoopifyLists::majority(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of majority.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_majority {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_majority>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(_sv.v())) {
          _result = std::make_pair(x, UINT64_C(1));
        } else {
          _stack.emplace_back(_after_majority{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_majority>(_popped));
      _stack.pop_back();
      auto [cand, cnt] = std::move(_result);
      if (x == cand) {
        _result = std::make_pair(cand, cnt + 1);
      } else if (cnt == 0) {
        _result = std::make_pair(x, UINT64_C(1));
      } else {
        _result = std::make_pair(cand, std::sub_sat(cnt, UINT64_C(1)));
      }
    }
  }
  return _result;
}

LoopifyLists::list<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>
LoopifyLists::zip3(const LoopifyLists::list<uint64_t> &l1,
                   const LoopifyLists::list<uint64_t> &l2,
                   const LoopifyLists::list<uint64_t> &l3) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<
      LoopifyLists::list<std::pair<std::pair<uint64_t, uint64_t>,
                                   uint64_t>>> _root{};
  std::shared_ptr<
      LoopifyLists::list<std::pair<std::pair<uint64_t, uint64_t>,
                                   uint64_t>>> *_write = nullptr;
  const LoopifyLists::list<uint64_t> *cur_l3 = &l3;
  const LoopifyLists::list<uint64_t> *cur_l2 = &l2;
  const LoopifyLists::list<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l1->v())) {
      auto _value =
          list<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyLists::list<
                      std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l2->v())) {
        auto _value =
            list<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::nil();
        (_write ? *(*_write = std::make_shared<LoopifyLists::list<
                        std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l2->v());
        if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(
                cur_l3->v())) {
          auto _value =
              list<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::nil();
          (_write ? *(*_write = std::make_shared<LoopifyLists::list<
                          std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                          std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[z, zs] =
              std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l3->v());
          auto _cell = LoopifyLists::list<
              std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Cons(
              std::make_pair(std::make_pair(x, y), z), nullptr);
          LoopifyLists::list<std::pair<std::pair<uint64_t, uint64_t>,
                                       uint64_t>> &_node = _write
              ? *(*_write = std::make_shared<LoopifyLists::list<
                      std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                      std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<LoopifyLists::list<
                  std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Cons>(
                  _node.v_mut())
                  .l;
          cur_l3 = zs.get();
          cur_l2 = ys.get();
          cur_l1 = xs.get();
          continue;
        }
      }
    }
  }
  return std::move(*_root);
}

std::pair<uint64_t, uint64_t>
LoopifyLists::sum_and_count(const LoopifyLists::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_and_count.
  struct _call {
    const LoopifyLists::list<uint64_t> *l;
  };

  struct _after_sum_and_count {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_and_count>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyLists::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, xs] =
            std::get<LoopifyLists::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_sum_and_count{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_and_count>(_popped));
      _stack.pop_back();
      auto [s, c] = std::move(_result);
      _result = std::make_pair(x + s, c + 1);
    }
  }
  return _result;
}

std::optional<uint64_t>
LoopifyLists::elem_at(uint64_t n, const LoopifyLists::list<uint64_t> &l) {
  // Tail recursion as a loop.
  const LoopifyLists::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyLists::list<uint64_t>::Nil>(cur_l->v())) {
      return std::optional<uint64_t>();
    } else {
      const auto &[x, xs] =
          std::get<LoopifyLists::list<uint64_t>::Cons>(cur_l->v());
      if (n == 0) {
        return std::make_optional<uint64_t>(x);
      }
      cur_l = xs.get();
      n = std::sub_sat(n, UINT64_C(1));
    }
  }
}
