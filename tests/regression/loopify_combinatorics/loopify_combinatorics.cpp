#include "loopify_combinatorics.h"

List<uint64_t> LoopifyCombinatorics::remove(uint64_t x,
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
        auto _value = *ys;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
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

List<List<uint64_t>>
LoopifyCombinatorics::map_cons(uint64_t x, const List<List<uint64_t>> &lsts) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<List<uint64_t>> *cur_lsts = &lsts;
  while (true) {
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(cur_lsts->v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[p, ps] = std::get<List<List<uint64_t>>::Cons>(cur_lsts->v());
      auto _cell =
          List<List<uint64_t>>::Cons(List<uint64_t>::cons(x, p), nullptr);
      List<List<uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
      cur_lsts = ps.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyCombinatorics::perms_choices_fuel(
    uint64_t fuel, const List<uint64_t> &choices, const List<uint64_t> &orig) {
  // Explicit stack for the non-tail recursion of perms_choices_fuel.
  struct _call {
    List<uint64_t> orig;
    List<uint64_t> choices;
    uint64_t fuel;
  };

  struct _after_perms_choices_fuel {
    uint64_t x;
  };

  struct _after_first_perms_choices_fuel {
    uint64_t f;
    uint64_t x;
    std::shared_ptr<List<uint64_t>> xs;
    List<uint64_t> orig;
  };

  struct _after_second_perms_choices_fuel {
    uint64_t x;
    List<List<uint64_t>> perms_choices_fuel_result;
  };

  using _frame = std::variant<_call, _after_perms_choices_fuel,
                              _after_first_perms_choices_fuel,
                              _after_second_perms_choices_fuel>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{orig, choices, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [orig, choices, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<List<uint64_t>>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(choices.v_mut())) {
          _result = List<List<uint64_t>>::nil();
        } else {
          auto &[x, xs] = std::get<List<uint64_t>::Cons>(choices.v_mut());
          List<uint64_t> remaining = remove(x, orig);
          if (std::holds_alternative<List<uint64_t>::Nil>(remaining.v())) {
            _stack.emplace_back(_after_perms_choices_fuel{x});
            _stack.emplace_back(_call{std::move(orig), *xs, f});
          } else {
            _stack.emplace_back(
                _after_first_perms_choices_fuel{f, x, xs, std::move(orig)});
            _stack.emplace_back(_call{remaining, remaining, f});
          }
        }
      }
    } else if (std::holds_alternative<_after_perms_choices_fuel>(_popped)) {
      auto [x] = std::move(std::get<_after_perms_choices_fuel>(_popped));
      _stack.pop_back();
      _result =
          map_cons(x, List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                                 List<List<uint64_t>>::nil()))
              .app(std::move(_result));
    } else if (std::holds_alternative<_after_first_perms_choices_fuel>(_popped)) {
      auto [f, x, xs, orig] =
          std::move(std::get<_after_first_perms_choices_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_perms_choices_fuel{x, std::move(_result)});
      _stack.emplace_back(_call{std::move(orig), *xs, f});
    } else {
      auto [x, perms_choices_fuel_result] =
          std::move(std::get<_after_second_perms_choices_fuel>(_popped));
      _stack.pop_back();
      _result = map_cons(x, perms_choices_fuel_result).app(std::move(_result));
    }
  }
  return _result;
}

List<List<uint64_t>>
LoopifyCombinatorics::permutations_fuel(uint64_t fuel,
                                        const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                      List<List<uint64_t>>::nil());
  } else {
    return perms_choices_fuel(fuel, l, l);
  }
}

uint64_t LoopifyCombinatorics::len_list(const List<uint64_t> &l) {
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

uint64_t LoopifyCombinatorics::factorial_impl(uint64_t n) {
  // Explicit stack for the non-tail recursion of factorial_impl.
  struct _call {
    uint64_t n;
  };

  struct _after_factorial_impl {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_factorial_impl>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 1;
      } else {
        uint64_t m = n - 1;
        _stack.emplace_back(_after_factorial_impl{n});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [n] = std::move(std::get<_after_factorial_impl>(_popped));
      _stack.pop_back();
      _result = n * _result;
    }
  }
  return _result;
}

List<List<uint64_t>>
LoopifyCombinatorics::permutations(const List<uint64_t> &l) {
  return permutations_fuel(factorial_impl(len_list(l)), l);
}

List<List<uint64_t>>
LoopifyCombinatorics::subsequences(const List<uint64_t> &l) {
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
      auto map_prepend =
          [&](const List<List<uint64_t>> &lst) -> List<List<uint64_t>> {
            // Explicit stack for the non-tail recursion of map_prepend.
            struct _call {
              const List<List<uint64_t>> *lst;
            };

            struct _after_map_prepend {
              List<uint64_t> s;
            };

            using _frame = std::variant<_call, _after_map_prepend>;
            List<List<uint64_t>> _result{};
            crane::small_vector<_frame> _stack;
            _stack.emplace_back(_call{&lst});
            while (!_stack.empty()) {
              _frame &_popped = _stack.back();
              if (std::holds_alternative<_call>(_popped)) {
                auto [lst_ptr] = std::move(std::get<_call>(_popped));
                _stack.pop_back();
                const List<List<uint64_t>> &lst = *lst_ptr;
                if (std::holds_alternative<List<List<uint64_t>>::Nil>(lst.v())) {
                  _result = List<List<uint64_t>>::nil();
                } else {
                  const auto &[s, ss] =
                      std::get<List<List<uint64_t>>::Cons>(lst.v());
                  _stack.emplace_back(_after_map_prepend{s});
                  _stack.emplace_back(_call{ss.get()});
                }
              } else {
                auto [s] = std::move(std::get<_after_map_prepend>(_popped));
                _stack.pop_back();
                _result = List<List<uint64_t>>::cons(
                    List<uint64_t>::cons(x, std::move(s)), std::move(_result));
              }
            }
            return _result;
          };
      _result = rest.app(map_prepend(rest));
    }
  }
  return _result;
}

List<std::pair<uint64_t, uint64_t>>
LoopifyCombinatorics::map_pairs(uint64_t y, const List<uint64_t> &l) {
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
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
          std::make_pair(x, y), nullptr);
      List<std::pair<uint64_t, uint64_t>> &_node = _write
          ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyCombinatorics::cartesian(const List<uint64_t> &l1,
                                const List<uint64_t> &l2) {
  // Explicit stack for the non-tail recursion of cartesian.
  struct _call {
    const List<uint64_t> *l2;
  };

  struct _after_cartesian {
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_cartesian>;
  List<std::pair<uint64_t, uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l2});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l2_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l2 = *l2_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
        _result = List<std::pair<uint64_t, uint64_t>>::nil();
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(l2.v());
        _stack.emplace_back(_after_cartesian{y});
        _stack.emplace_back(_call{ys.get()});
      }
    } else {
      auto [y] = std::move(std::get<_after_cartesian>(_popped));
      _stack.pop_back();
      _result = map_pairs(y, l1).app(std::move(_result));
    }
  }
  return _result;
}

List<List<uint64_t>> LoopifyCombinatorics::power_set(const List<uint64_t> &l) {
  return subsequences(l);
}

List<List<uint64_t>>
LoopifyCombinatorics::insert_everywhere(uint64_t x, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of insert_everywhere.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_insert_everywhere {
    List<uint64_t> l;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_insert_everywhere>;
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
        _result = List<List<uint64_t>>::cons(
            List<uint64_t>::cons(x, List<uint64_t>::nil()),
            List<List<uint64_t>>::nil());
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_insert_everywhere{l, y});
        _stack.emplace_back(_call{ys.get()});
      }
    } else {
      auto [l, y] = std::move(std::get<_after_insert_everywhere>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> rest = std::move(_result);
      auto prepend_y =
          [&](const List<List<uint64_t>> &lsts) -> List<List<uint64_t>> {
            // Explicit stack for the non-tail recursion of prepend_y.
            struct _call {
              const List<List<uint64_t>> *lsts;
            };

            struct _after_prepend_y {
              List<uint64_t> lst;
            };

            using _frame = std::variant<_call, _after_prepend_y>;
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
                  _stack.emplace_back(_after_prepend_y{lst});
                  _stack.emplace_back(_call{lsts_.get()});
                }
              } else {
                auto [lst] = std::move(std::get<_after_prepend_y>(_popped));
                _stack.pop_back();
                _result = List<List<uint64_t>>::cons(
                    List<uint64_t>::cons(y, std::move(lst)),
                    std::move(_result));
              }
            }
            return _result;
          };
      _result = List<List<uint64_t>>::cons(
          List<uint64_t>::cons(x, std::move(l)), prepend_y(std::move(rest)));
    }
  }
  return _result;
}

bool LoopifyCombinatorics::elem(uint64_t x, const List<uint64_t> &l) {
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

uint64_t LoopifyCombinatorics::len_impl(const List<uint64_t> &l) {
  return len_list(l);
}

List<uint64_t> LoopifyCombinatorics::dedup_fuel(uint64_t fuel,
                                                const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of dedup_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t fuel;
  };

  struct _after_dedup_fuel {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_dedup_fuel>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (fuel == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<uint64_t>::nil();
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_dedup_fuel{x});
          _stack.emplace_back(_call{xs.get(), f});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_dedup_fuel>(_popped));
      _stack.pop_back();
      List<uint64_t> rest = std::move(_result);
      if (elem(x, rest)) {
        _result = std::move(rest);
      } else {
        _result = List<uint64_t>::cons(x, std::move(rest));
      }
    }
  }
  return _result;
}

List<uint64_t> LoopifyCombinatorics::dedup(const List<uint64_t> &l) {
  return dedup_fuel(len_impl(l), l);
}
