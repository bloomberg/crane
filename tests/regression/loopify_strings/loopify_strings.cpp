#include "loopify_strings.h"

List<uint64_t> LoopifyStrings::append(const List<uint64_t> &l1,
                                      List<uint64_t> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = std::move(l2);
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[h, t] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      auto _cell = List<uint64_t>::Cons(h, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l1 = t.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyStrings::join_with(uint64_t sep,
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
      auto &&_sv = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _cell =
            List<uint64_t>::Cons(x, std::make_shared<List<uint64_t>>(
                                        List<uint64_t>::Cons(sep, nullptr)));
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<uint64_t>::Cons>(
                std::get<List<uint64_t>::Cons>(_node.v_mut()).l->v_mut())
                .l;
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyStrings::repeat_string(const List<uint64_t> &s,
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
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_repeat_string{});
        _stack.emplace_back(_call{n_});
      }
    } else {
      _stack.pop_back();
      _result = append(s, std::move(_result));
    }
  }
  return _result;
}

List<uint64_t>
LoopifyStrings::repeat_with_sep(List<uint64_t> s, const List<uint64_t> &sep,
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
        uint64_t n_ = n - 1;
        if (n_ == 0) {
          _result = s;
        } else {
          _stack.emplace_back(_after_repeat_with_sep{});
          _stack.emplace_back(_call{n_});
        }
      }
    } else {
      _stack.pop_back();
      _result = append(s, append(sep, std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t>
LoopifyStrings::string_chain_fuel(uint64_t fuel, const List<uint64_t> &s,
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
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = List<uint64_t>::nil();
        } else {
          _stack.emplace_back(_after_string_chain_fuel{});
          _stack.emplace_back(
              _call{std::sub_sat<uint64_t>(n, UINT64_C(1)), fuel_});
        }
      }
    } else {
      _stack.pop_back();
      _result = append(s, append(sep, append(_result, end_marker)));
    }
  }
  return _result;
}

List<uint64_t> LoopifyStrings::string_chain(const List<uint64_t> &s, uint64_t n,
                                            const List<uint64_t> &sep,
                                            List<uint64_t> end_marker) {
  return string_chain_fuel(n, s, n, sep, std::move(end_marker));
}

List<uint64_t> LoopifyStrings::reverse(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of reverse.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_reverse {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_reverse>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_reverse{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_reverse>(_popped));
      _stack.pop_back();
      _result = append(_result, List<uint64_t>::cons(x, List<uint64_t>::nil()));
    }
  }
  return _result;
}

bool LoopifyStrings::list_eq(const List<uint64_t> &l1,
                             const List<uint64_t> &l2) {
  // Explicit stack for the non-tail recursion of list_eq.
  struct _call {
    const List<uint64_t> *l2;
    const List<uint64_t> *l1;
  };

  struct _after_list_eq {
    uint64_t x;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_list_eq>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l2, &l1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l2_ptr, l1_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l2 = *l2_ptr;
      const List<uint64_t> &l1 = *l1_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
        if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
          _result = true;
        } else {
          _result = false;
        }
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l1.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
          _result = false;
        } else {
          const auto &[y, ys] = std::get<List<uint64_t>::Cons>(l2.v());
          _stack.emplace_back(_after_list_eq{x, y});
          _stack.emplace_back(_call{ys.get(), xs.get()});
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_list_eq>(_popped));
      _stack.pop_back();
      _result = x == y && _result;
    }
  }
  return _result;
}

bool LoopifyStrings::is_palindrome(const List<uint64_t> &l) {
  return list_eq(l, reverse(l));
}

List<uint64_t> LoopifyStrings::intersperse(uint64_t sep,
                                           const List<uint64_t> &l) {
  return join_with(sep, l);
}

List<uint64_t> LoopifyStrings::intercalate(const List<uint64_t> &sep,
                                           const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of intercalate.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_intercalate {
    List<uint64_t> x;
  };

  using _frame = std::variant<_call, _after_intercalate>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ll});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ll_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<uint64_t>> &ll = *ll_ptr;
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(ll.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<List<List<uint64_t>>::Nil>(_sv.v())) {
          _result = std::move(x);
        } else {
          _stack.emplace_back(_after_intercalate{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_intercalate>(_popped));
      _stack.pop_back();
      _result = append(x, append(sep, std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> LoopifyStrings::replicate(uint64_t n, uint64_t x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (n != 0) {
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --n;
    continue;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyStrings::run_length_aux(uint64_t current, uint64_t count,
                               const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      if (count == 0) {
        auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _value = List<std::pair<uint64_t, uint64_t>>::cons(
            std::make_pair(current, count),
            List<std::pair<uint64_t, uint64_t>>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x == current) {
        cur_l = xs.get();
        ++count;
        continue;
      }
      if (count == 0) {
        cur_l = xs.get();
        count = 1;
        current = x;
        continue;
      }
      auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
          std::make_pair(current, count), nullptr);
      List<std::pair<uint64_t, uint64_t>> &_node = _write
          ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      count = 1;
      current = x;
      continue;
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyStrings::run_length_encode(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<std::pair<uint64_t, uint64_t>>::nil();
  } else {
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
    return run_length_aux(x, 1, *xs);
  }
}
