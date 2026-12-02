#include "loopify_list_subsequences.h"

List<List<uint64_t>>
LoopifyListSubsequences::map_cons_helper(uint64_t x,
                                         const List<List<uint64_t>> &ll) {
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
      const auto &[t, ts] = std::get<List<List<uint64_t>>::Cons>(cur_ll->v());
      auto _cell =
          List<List<uint64_t>>::Cons(List<uint64_t>::cons(x, t), nullptr);
      List<List<uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
      cur_ll = ts.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyListSubsequences::tails(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                               List<List<uint64_t>>::nil());
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[_, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<List<uint64_t>>::Cons(*cur_l, nullptr);
      List<List<uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifyListSubsequences::inits_fuel(uint64_t fuel, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of inits_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t fuel;
  };

  struct _after_inits_fuel {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_inits_fuel>;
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
        _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                             List<List<uint64_t>>::nil());
      } else {
        uint64_t fuel_ = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                               List<List<uint64_t>>::nil());
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_inits_fuel{x});
          _stack.emplace_back(_call{xs.get(), fuel_});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_inits_fuel>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> rest = std::move(_result);
      _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                           map_cons_helper(x, rest));
    }
  }
  return _result;
}

List<List<uint64_t>> LoopifyListSubsequences::inits(const List<uint64_t> &l) {
  return inits_fuel(l.length(), l);
}

List<uint64_t> LoopifyListSubsequences::init_list(const List<uint64_t> &l) {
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

List<uint64_t> LoopifyListSubsequences::snoc(const List<uint64_t> &l,
                                             uint64_t x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[h, t] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<uint64_t>::Cons(h, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = t.get();
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyListSubsequences::last_elem(const List<uint64_t> &l) {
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

uint64_t LoopifyListSubsequences::nth_elem(uint64_t n,
                                           const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return 0;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (n == 0) {
        return x;
      }
      cur_l = xs.get();
      n = std::sub_sat(n, UINT64_C(1));
    }
  }
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyListSubsequences::split_at(uint64_t n, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of split_at.
  struct _call {
    const List<uint64_t> *l;
    uint64_t n;
  };

  struct _after_split_at {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_split_at>;
  std::pair<List<uint64_t>, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (n == 0) {
        _result = std::make_pair(List<uint64_t>::nil(), l);
      } else {
        uint64_t n_ = n - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result =
              std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_split_at{x});
          _stack.emplace_back(_call{xs.get(), n_});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_split_at>(_popped));
      _stack.pop_back();
      auto [before, after] = std::move(_result);
      _result = std::make_pair(List<uint64_t>::cons(x, std::move(before)),
                               std::move(after));
    }
  }
  return _result;
}
