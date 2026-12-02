#include "loopify_list_pairing.h"

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyListPairing::unzip(const List<std::pair<uint64_t, uint64_t>> &l) {
  // Explicit stack for the non-tail recursion of unzip.
  struct _call {
    const List<std::pair<uint64_t, uint64_t>> *l;
  };

  struct _after_unzip {
    uint64_t a;
    uint64_t b;
  };

  using _frame = std::variant<_call, _after_unzip>;
  std::pair<List<uint64_t>, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<std::pair<uint64_t, uint64_t>> &l = *l_ptr;
      if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
              l.v())) {
        _result = std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
      } else {
        const auto &[p, rest] =
            std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(l.v());
        const auto &[a, b] = p;
        _stack.emplace_back(_after_unzip{a, b});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [a, b] = std::move(std::get<_after_unzip>(_popped));
      _stack.pop_back();
      auto [xs, ys] = std::move(_result);
      _result = std::make_pair(List<uint64_t>::cons(a, std::move(xs)),
                               List<uint64_t>::cons(b, std::move(ys)));
    }
  }
  return _result;
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyListPairing::swizzle(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of swizzle.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_swizzle {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_swizzle>;
  std::pair<List<uint64_t>, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_swizzle{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_swizzle>(_popped));
      _stack.pop_back();
      auto [odds, evens] = std::move(_result);
      _result = std::make_pair(List<uint64_t>::cons(x, std::move(evens)),
                               std::move(odds));
    }
  }
  return _result;
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyListPairing::partition(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of partition.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_partition {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_partition>;
  std::pair<List<uint64_t>, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_partition{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_partition>(_popped));
      _stack.pop_back();
      auto [yes, no] = std::move(_result);
      if (x % UINT64_C(2) == UINT64_C(0)) {
        _result = std::make_pair(List<uint64_t>::cons(x, std::move(yes)),
                                 std::move(no));
      } else {
        _result = std::make_pair(std::move(yes),
                                 List<uint64_t>::cons(x, std::move(no)));
      }
    }
  }
  return _result;
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListPairing::zip_longest_fuel(uint64_t fuel, const List<uint64_t> &l1,
                                     const List<uint64_t> &l2,
                                     uint64_t default_) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  List<uint64_t> cur_l2 = l2;
  List<uint64_t> cur_l1 = l1;
  while (true) {
    if (fuel == 0) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1.v())) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2.v())) {
        auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2.v());
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(default_, y), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        cur_l2 = List<uint64_t>(*ys);
        cur_l1 = List<uint64_t>::nil();
        fuel = fuel_;
        continue;
      }
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1.v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2.v())) {
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(x, default_), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        cur_l2 = List<uint64_t>::nil();
        cur_l1 = List<uint64_t>(*xs);
        fuel = fuel_;
        continue;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2.v());
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(x, y), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        cur_l2 = List<uint64_t>(*ys);
        cur_l1 = List<uint64_t>(*xs);
        fuel = fuel_;
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListPairing::zip_longest(const List<uint64_t> &l1,
                                const List<uint64_t> &l2, uint64_t default_) {
  uint64_t len1 = l1.length();
  uint64_t len2 = l2.length();
  uint64_t maxlen;
  if (len1 < len2) {
    maxlen = len2;
  } else {
    maxlen = len1;
  }
  return zip_longest_fuel(maxlen, l1, l2, default_);
}

List<uint64_t> LoopifyListPairing::zipWith(const List<uint64_t> &l1,
                                           const List<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
        auto _cell = List<uint64_t>::Cons(x + y, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l2 = ys.get();
        cur_l1 = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifyListPairing::split_even_odd(const List<uint64_t> &l) {
  return partition(l);
}
