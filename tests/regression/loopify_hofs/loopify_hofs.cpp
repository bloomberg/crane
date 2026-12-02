#include "loopify_hofs.h"

bool LoopifyHofs::is_prefix_of(const List<uint64_t> &l1,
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

List<uint64_t>
LoopifyHofs::lookup_all(uint64_t key,
                        const List<std::pair<uint64_t, uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
            cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[p, xs] =
          std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(cur_l->v());
      const auto &[k, v] = p;
      if (k == key) {
        auto _cell = List<uint64_t>::Cons(v, nullptr);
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

uint64_t LoopifyHofs::head_default(uint64_t default_, const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return default_;
  } else {
    const auto &[h, _] = std::get<List<uint64_t>::Cons>(l.v());
    return h;
  }
}

List<List<uint64_t>> LoopifyHofs::subsequences(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of subsequences.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_subsequences {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_subsequences>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                             List<List<uint64_t>>::nil());
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_subsequences{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_subsequences>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> rest = std::move(_result);
      auto map_cons_x =
          [&](const List<List<uint64_t>> &lsts) -> List<List<uint64_t>> {
            // Explicit stack for the non-tail recursion of map_cons_x.
            struct _call {
              const List<List<uint64_t>> *lsts;
            };

            struct _after_map_cons_x {
              List<uint64_t> lst;
            };

            using _frame = std::variant<_call, _after_map_cons_x>;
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
                  const auto &[lst, rest_lsts] =
                      std::get<List<List<uint64_t>>::Cons>(lsts.v());
                  _stack.emplace_back(_after_map_cons_x{lst});
                  _stack.emplace_back(_call{rest_lsts.get()});
                }
              } else {
                auto [lst] = std::move(std::get<_after_map_cons_x>(_popped));
                _stack.pop_back();
                _result = List<List<uint64_t>>::cons(
                    List<uint64_t>::cons(x, std::move(lst)),
                    std::move(_result));
              }
            }
            return _result;
          };
      _result = rest.app(map_cons_x(rest));
    }
  }
  return _result;
}

List<std::pair<uint64_t, uint64_t>>
LoopifyHofs::pair_with_all(uint64_t x, const List<uint64_t> &l) {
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
    } else {
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
          std::make_pair(x, y), nullptr);
      List<std::pair<uint64_t, uint64_t>> &_node = _write
          ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
      cur_l = ys.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyHofs::cartesian(const List<uint64_t> &l1, const List<uint64_t> &l2) {
  // Explicit stack for the non-tail recursion of cartesian.
  struct _call {
    const List<uint64_t> *l1;
  };

  struct _after_cartesian {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_cartesian>;
  List<std::pair<uint64_t, uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l1_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l1 = *l1_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
        _result = List<std::pair<uint64_t, uint64_t>>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l1.v());
        _stack.emplace_back(_after_cartesian{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_cartesian>(_popped));
      _stack.pop_back();
      _result = pair_with_all(x, l2).app(std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyHofs::longest_run_fuel(uint64_t fuel,
                                             const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of longest_run_fuel.
  struct _call {
    List<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_longest_run_fuel {
    uint64_t x;
  };

  struct _after_longest_run_fuel_in_false {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_longest_run_fuel,
                              _after_longest_run_fuel_in_false>;
  List<uint64_t> _result{};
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
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
          _result = List<uint64_t>::nil();
        } else {
          auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v_mut());
          auto &&_sv0 = *l0;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
            _result = List<uint64_t>::cons(std::move(x), List<uint64_t>::nil());
          } else {
            const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
            if (x == y) {
              _stack.emplace_back(_after_longest_run_fuel{x});
            } else {
              _stack.emplace_back(_after_longest_run_fuel_in_false{x});
            }
            _stack.emplace_back(
                _call{List<uint64_t>::cons(y, crane::shared_child(rest)), f});
          }
        }
      }
    } else if (std::holds_alternative<_after_longest_run_fuel>(_popped)) {
      auto [x] = std::move(std::get<_after_longest_run_fuel>(_popped));
      _stack.pop_back();
      _result = List<uint64_t>::cons(x, std::move(_result));
    } else {
      auto [x] = std::move(std::get<_after_longest_run_fuel_in_false>(_popped));
      _stack.pop_back();
      List<uint64_t> rec_result = std::move(_result);
      if (std::holds_alternative<List<uint64_t>::Nil>(rec_result.v())) {
        _result = List<uint64_t>::cons(x, List<uint64_t>::nil());
      } else {
        const auto &[h, _] = std::get<List<uint64_t>::Cons>(rec_result.v());
        x == h;
        _result = std::move(rec_result);
      }
    }
  }
  return _result;
}

List<uint64_t> LoopifyHofs::longest_run(const List<uint64_t> &l) {
  return longest_run_fuel(l.length(), l);
}

List<List<uint64_t>> LoopifyHofs::power_set(const List<uint64_t> &l) {
  return subsequences(l);
}
