#include "loopify_list_of_lists.h"

List<uint64_t> LoopifyListOfLists::intercalate(const List<uint64_t> &sep,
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
      _result = x.app(sep.app(std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListOfLists::map_hd(const List<List<uint64_t>> &ll) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<List<uint64_t>> *cur_ll = &ll;
  while (true) {
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_ll->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(cur_ll->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        cur_ll = rest.get();
        continue;
      } else {
        const auto &[h, _] = std::get<List<uint64_t>::Cons>(l.v());
        auto _cell = List<uint64_t>::Cons(h, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_ll = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifyListOfLists::map_tl(const List<List<uint64_t>> &ll) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<List<uint64_t>> *cur_ll = &ll;
  while (true) {
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_ll->v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(cur_ll->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        cur_ll = rest.get();
        continue;
      } else {
        const auto &[_, t] = std::get<List<uint64_t>::Cons>(l.v());
        auto _cell = List<List<uint64_t>>::Cons(*t, nullptr);
        List<List<uint64_t>> &_node =
            _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
        cur_ll = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

bool LoopifyListOfLists::all_empty(const List<List<uint64_t>> &ll) {
  // Tail recursion as a loop.
  const List<List<uint64_t>> *cur_ll = &ll;
  while (true) {
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_ll->v())) {
      return true;
    } else {
      const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(cur_ll->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        cur_ll = rest.get();
      } else {
        return false;
      }
    }
  }
}

List<List<uint64_t>>
LoopifyListOfLists::transpose_fuel(uint64_t fuel,
                                   const List<List<uint64_t>> &ll) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  List<List<uint64_t>> cur_ll = ll;
  while (true) {
    if (fuel == 0) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_ll.v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l, _] = std::get<List<List<uint64_t>>::Cons>(cur_ll.v());
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        auto _value = List<List<uint64_t>>::nil();
        (_write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        if (all_empty(cur_ll)) {
          auto _value = List<List<uint64_t>>::nil();
          (_write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                          std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        }
        List<uint64_t> heads = map_hd(cur_ll);
        List<List<uint64_t>> tails = map_tl(cur_ll);
        auto _cell = List<List<uint64_t>>::Cons(std::move(heads), nullptr);
        List<List<uint64_t>> &_node =
            _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
        cur_ll = std::move(tails);
        fuel = fuel_;
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyListOfLists::list_len(const List<uint64_t> &l) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[_, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      ++_pending;
      cur_l = xs.get();
    }
  }
}

uint64_t LoopifyListOfLists::total_length(const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of total_length.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_total_length {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _after_total_length>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ll});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ll_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<uint64_t>> &ll = *ll_ptr;
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(ll.v())) {
        _result = 0;
      } else {
        const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        _stack.emplace_back(_after_total_length{l});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [l] = std::move(std::get<_after_total_length>(_popped));
      _stack.pop_back();
      _result = list_len(l) + _result;
    }
  }
  return _result;
}

List<List<uint64_t>>
LoopifyListOfLists::transpose(const List<List<uint64_t>> &ll) {
  return transpose_fuel(total_length(ll), ll);
}

List<uint64_t> LoopifyListOfLists::flatten(const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of flatten.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_flatten {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _after_flatten>;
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
        const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        _stack.emplace_back(_after_flatten{l});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [l] = std::move(std::get<_after_flatten>(_popped));
      _stack.pop_back();
      _result = l.app(std::move(_result));
    }
  }
  return _result;
}

uint64_t LoopifyListOfLists::count_total(const List<List<uint64_t>> &ll) {
  return total_length(ll);
}

List<uint64_t> LoopifyListOfLists::firsts(const List<List<uint64_t>> &ll) {
  return map_hd(ll);
}

bool LoopifyListOfLists::all_nil(const List<List<uint64_t>> &ll) {
  return all_empty(ll);
}

List<std::pair<List<uint64_t>, List<uint64_t>>>
LoopifyListOfLists::zip_lists(const List<List<uint64_t>> &ll1,
                              const List<List<uint64_t>> &ll2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<List<uint64_t>, List<uint64_t>>>> _root{};
  std::shared_ptr<List<std::pair<List<uint64_t>, List<uint64_t>>>> *_write =
      nullptr;
  const List<List<uint64_t>> *cur_ll2 = &ll2;
  const List<List<uint64_t>> *cur_ll1 = &ll1;
  while (true) {
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_ll1->v())) {
      auto _value = List<std::pair<List<uint64_t>, List<uint64_t>>>::nil();
      (_write ? *(*_write = std::make_shared<
                      List<std::pair<List<uint64_t>, List<uint64_t>>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l1, rest1] =
          std::get<List<List<uint64_t>>::Cons>(cur_ll1->v());
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_ll2->v())) {
        auto _value = List<std::pair<List<uint64_t>, List<uint64_t>>>::nil();
        (_write ? *(*_write = std::make_shared<
                        List<std::pair<List<uint64_t>, List<uint64_t>>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[l2, rest2] =
            std::get<List<List<uint64_t>>::Cons>(cur_ll2->v());
        auto _cell = List<std::pair<List<uint64_t>, List<uint64_t>>>::Cons(
            std::make_pair(l1, l2), nullptr);
        List<std::pair<List<uint64_t>, List<uint64_t>>> &_node =
            _write ? *(*_write = std::make_shared<
                           List<std::pair<List<uint64_t>, List<uint64_t>>>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<List<uint64_t>, List<uint64_t>>>::Cons>(
                _node.v_mut())
                .l;
        cur_ll2 = rest2.get();
        cur_ll1 = rest1.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyListOfLists::max_length(const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of max_length.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_max_length {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _after_max_length>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ll});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ll_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<uint64_t>> &ll = *ll_ptr;
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(ll.v())) {
        _result = 0;
      } else {
        const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        _stack.emplace_back(_after_max_length{l});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [l] = std::move(std::get<_after_max_length>(_popped));
      _stack.pop_back();
      _result = std::max(list_len(l), _result);
    }
  }
  return _result;
}
