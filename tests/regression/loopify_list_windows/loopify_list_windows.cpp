#include "loopify_list_windows.h"

uint64_t LoopifyListWindows::len(const List<uint64_t> &l) {
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[_, xs] = *c;
    ++_pending;
    cur_l = xs.get();
  }
  return _pending;
}

List<List<uint64_t>>
LoopifyListWindows::map_cons_helper(uint64_t x,
                                    const List<List<uint64_t>> &ll) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<List<uint64_t>> *cur_ll = &ll;
  while (const auto *c =
             std::get_if<List<List<uint64_t>>::Cons>(&cur_ll->v())) {
    const auto &[r, rs] = *c;
    auto _cell =
        List<List<uint64_t>>::Cons(List<uint64_t>::cons(x, r), nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_ll = rs.get();
  }
  auto _value = List<List<uint64_t>>::nil();
  (_write ? *(*_write =
                  std::make_shared<List<List<uint64_t>>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListWindows::drop(uint64_t m, const List<uint64_t> &xs) {
  const List<uint64_t> *cur_xs = &xs;
  while (m != 0) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
      return List<uint64_t>::nil();
    }
    const auto &[_, ys] = std::get<List<uint64_t>::Cons>(cur_xs->v());
    cur_xs = ys.get();
    --m;
  }
  return *cur_xs;
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyListWindows::span_eq(uint64_t first, const List<uint64_t> &lst) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *lst;
  };

  struct _after_span_eq {
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_span_eq>;
  std::pair<List<uint64_t>, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&lst});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &lst = *std::get<_call>(_popped).lst;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(lst.v())) {
        _result = std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(lst.v());
        if (first == y) {
          _stack.emplace_back(_after_span_eq{y});
          _stack.emplace_back(_call{ys.get()});
        } else {
          _result = std::make_pair(List<uint64_t>::nil(), lst);
        }
      }
    } else {
      auto [y] = std::move(std::get<_after_span_eq>(_popped));
      _stack.pop_back();
      auto [s, r] = std::move(_result);
      _result =
          std::make_pair(List<uint64_t>::cons(y, std::move(s)), std::move(r));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListWindows::differences(const List<uint64_t> &l) {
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
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, _] = std::get<List<uint64_t>::Cons>(xs->v());
    auto _cell = List<uint64_t>::Cons(crane::saturating_sub(y, x), nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListWindows::sliding_pairs(const List<uint64_t> &l) {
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
    const auto &[a, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[b, _] = std::get<List<uint64_t>::Cons>(xs->v());
    auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(std::make_pair(a, b),
                                                           nullptr);
    List<std::pair<uint64_t, uint64_t>> &_node = _write
        ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyListWindows::inits(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_inits {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_inits>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                             List<List<uint64_t>>::nil());
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_inits{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_inits>(_popped));
      _stack.pop_back();
      _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                           map_cons_helper(x, _result));
    }
  }
  return _result;
}

List<List<uint64_t>> LoopifyListWindows::tails(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[_, xs] = *c;
    auto _cell = List<List<uint64_t>>::Cons(*cur_l, nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
  }
  auto _value = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                           List<List<uint64_t>>::nil());
  (_write ? *(*_write =
                  std::make_shared<List<List<uint64_t>>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListWindows::take(uint64_t n, const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (n == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t n_ = n - 1;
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
    n = n_;
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyListWindows::windows_fuel(uint64_t fuel, uint64_t n,
                                                      const List<uint64_t> &l) {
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
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[_, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (len(*cur_l) < n) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    auto _cell = List<List<uint64_t>>::Cons(take(n, *cur_l), nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
    fuel = fuel_;
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyListWindows::windows(uint64_t n,
                                                 const List<uint64_t> &l) {
  return windows_fuel(len(l), n, l);
}

List<List<uint64_t>> LoopifyListWindows::chunks_fuel(uint64_t fuel, uint64_t n,
                                                     const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  List<uint64_t> cur_l = l;
  while (true) {
    if (fuel == 0) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    List<uint64_t> chunk = take(n, cur_l);
    List<uint64_t> rest = drop(n, cur_l);
    auto _cell = List<List<uint64_t>>::Cons(std::move(chunk), nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l = std::move(rest);
    fuel = fuel_;
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyListWindows::chunks(uint64_t n,
                                                const List<uint64_t> &l) {
  return chunks_fuel(len(l), n, l);
}

List<List<uint64_t>> LoopifyListWindows::group_fuel(uint64_t fuel,
                                                    const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  List<uint64_t> cur_l = l;
  while (true) {
    if (fuel == 0) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
    auto [same, rest] = span_eq(x, *xs);
    auto _cell = List<List<uint64_t>>::Cons(
        List<uint64_t>::cons(x, std::move(same)), nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l = std::move(rest);
    fuel = fuel_;
    continue;
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyListWindows::group(const List<uint64_t> &l) {
  return group_fuel(len(l), l);
}
