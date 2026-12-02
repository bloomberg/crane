#include "loopify_list_transforms.h"

List<std::pair<uint64_t, uint64_t>>
LoopifyListTransforms::run_length_encode(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of run_length_encode.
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
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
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
          _stack.emplace_back(_after_run_length_encode{x});
          _stack.emplace_back(_call{xs.get()});
        }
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

List<uint64_t> LoopifyListTransforms::prefix_sums(uint64_t acc,
                                                  const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::cons(acc, List<uint64_t>::nil());
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<uint64_t>::Cons(acc, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      acc = acc + x;
      continue;
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListTransforms::sliding_pairs_fuel(uint64_t fuel,
                                          const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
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
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[a, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[b, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(a, b), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        fuel = fuel_;
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListTransforms::sliding_pairs(const List<uint64_t> &l) {
  uint64_t len = l.length();
  return sliding_pairs_fuel(len, l);
}

uint64_t LoopifyListTransforms::abs_diff(uint64_t x, uint64_t y) {
  if (y < x) {
    return std::sub_sat(x, y);
  }
  return std::sub_sat(y, x);
}

List<uint64_t>
LoopifyListTransforms::differences_fuel(uint64_t fuel,
                                        const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (fuel == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        auto _cell = List<uint64_t>::Cons(abs_diff(x, y), nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        fuel = fuel_;
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyListTransforms::differences(const List<uint64_t> &l) {
  uint64_t len = l.length();
  return differences_fuel(len, l);
}

List<uint64_t> LoopifyListTransforms::take(uint64_t n,
                                           const List<uint64_t> &l) {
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
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      n = n_;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyListTransforms::drop(uint64_t n,
                                           const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (n != 0) {
    uint64_t n_ = n - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return List<uint64_t>::nil();
    } else {
      const auto &[_, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = xs.get();
      n = n_;
    }
  }
  return *cur_l;
}

List<List<uint64_t>>
LoopifyListTransforms::chunks_of_fuel(uint64_t fuel, uint64_t n,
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
    if (n <= 0) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      auto _cell = List<List<uint64_t>>::Cons(take(n, cur_l), nullptr);
      List<List<uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
      cur_l = drop(n, cur_l);
      fuel = fuel_;
      continue;
    }
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyListTransforms::chunks_of(uint64_t n,
                                                      const List<uint64_t> &l) {
  uint64_t len = l.length();
  return chunks_of_fuel(len, n, l);
}

List<uint64_t>
LoopifyListTransforms::rotate_left_fuel(uint64_t fuel, uint64_t n,
                                        const List<uint64_t> &l) {
  // Tail recursion as a loop.
  List<uint64_t> cur_l = l;
  while (fuel != 0) {
    uint64_t fuel_ = fuel - 1;
    if (n <= 0) {
      return cur_l;
    }
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      return List<uint64_t>::nil();
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
      List<uint64_t> rotated =
          xs->app(List<uint64_t>::cons(x, List<uint64_t>::nil()));
      cur_l = std::move(rotated);
      n = std::sub_sat(n, UINT64_C(1));
      fuel = fuel_;
    }
  }
  return cur_l;
}

List<uint64_t> LoopifyListTransforms::rotate_left(uint64_t n,
                                                  const List<uint64_t> &l) {
  return rotate_left_fuel(n + 1, n, l);
}

List<uint64_t>
LoopifyListTransforms::uniq_sorted_fuel(uint64_t fuel,
                                        const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (fuel == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x == y) {
          cur_l = xs.get();
          fuel = fuel_;
          continue;
        }
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        fuel = fuel_;
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyListTransforms::uniq_sorted(const List<uint64_t> &l) {
  uint64_t len = l.length();
  return uniq_sorted_fuel(len, l);
}

uint64_t LoopifyListTransforms::step_sum(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of step_sum.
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
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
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
