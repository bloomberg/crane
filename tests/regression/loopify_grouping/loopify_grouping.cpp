#include "loopify_grouping.h"

List<List<uint64_t>>
LoopifyGrouping::prepend_to_groups(uint64_t x, bool same,
                                   const List<List<uint64_t>> &groups) {
  if (same) {
    if (std::holds_alternative<List<List<uint64_t>>::Nil>(groups.v())) {
      return List<List<uint64_t>>::cons(
          List<uint64_t>::cons(x, List<uint64_t>::nil()),
          List<List<uint64_t>>::nil());
    } else {
      const auto &[g, gs] = std::get<List<List<uint64_t>>::Cons>(groups.v());
      return List<List<uint64_t>>::cons(List<uint64_t>::cons(x, g),
                                        crane::shared_child(gs));
    }
  } else {
    return List<List<uint64_t>>::cons(
        List<uint64_t>::cons(x, List<uint64_t>::nil()), groups);
  }
}

List<List<uint64_t>> LoopifyGrouping::group_fuel(uint64_t fuel,
                                                 const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of group_fuel.
  struct _call {
    List<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_group_fuel {
    uint64_t x;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_group_fuel>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<List<uint64_t>>::nil();
      } else {
        uint64_t fuel_ = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
          _result = List<List<uint64_t>>::nil();
        } else {
          auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v_mut());
          auto &&_sv0 = *l0;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
            _result = List<List<uint64_t>>::cons(
                List<uint64_t>::cons(std::move(x), List<uint64_t>::nil()),
                List<List<uint64_t>>::nil());
          } else {
            const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
            _stack.emplace_back(_after_group_fuel{x, y});
            _stack.emplace_back(_call{
                List<uint64_t>::cons(y, crane::shared_child(rest)), fuel_});
          }
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_group_fuel>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> rec_result = std::move(_result);
      _result = prepend_to_groups(x, x == y, rec_result);
    }
  }
  return _result;
}

List<List<uint64_t>> LoopifyGrouping::group(const List<uint64_t> &l) {
  return group_fuel(l.length(), l);
}

bool LoopifyGrouping::elem(uint64_t x, const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return false;
    } else {
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        return true;
      }
      cur_l = ys.get();
    }
  }
}

List<uint64_t> LoopifyGrouping::nub(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of nub.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_nub {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_nub>;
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
        _stack.emplace_back(_after_nub{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_nub>(_popped));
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

List<uint64_t> LoopifyGrouping::remove_elem(uint64_t x,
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
        cur_l = ys.get();
        continue;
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

std::pair<std::pair<List<uint64_t>, List<uint64_t>>, List<uint64_t>>
LoopifyGrouping::partition3(uint64_t pivot, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of partition3.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_partition3 {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_partition3>;
  std::pair<std::pair<List<uint64_t>, List<uint64_t>>,
            List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(
            std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil()),
            List<uint64_t>::nil());
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_partition3{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_partition3>(_popped));
      _stack.pop_back();
      auto [p, greater] = std::move(_result);
      auto [less, equal] = std::move(p);
      if (x < pivot) {
        _result = std::make_pair(
            std::make_pair(List<uint64_t>::cons(x, std::move(less)),
                           std::move(equal)),
            std::move(greater));
      } else if (pivot < x) {
        _result =
            std::make_pair(std::make_pair(std::move(less), std::move(equal)),
                           List<uint64_t>::cons(x, std::move(greater)));
      } else {
        _result = std::make_pair(
            std::make_pair(std::move(less),
                           List<uint64_t>::cons(x, std::move(equal))),
            std::move(greater));
      }
    }
  }
  return _result;
}

uint64_t LoopifyGrouping::count_elem(uint64_t x, const List<uint64_t> &l) {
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
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        ++_pending;
      }
      cur_l = ys.get();
    }
  }
}

List<std::pair<uint64_t, uint64_t>>
LoopifyGrouping::group_pairs(const List<uint64_t> &l) {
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
      auto &&_sv = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto &&_sv1 = *xs;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv1.v())) {
          auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
          (_write ? *(*_write =
                          std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                              std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv1.v());
          auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
              std::make_pair(x, y), nullptr);
          List<std::pair<uint64_t, uint64_t>> &_node = _write
              ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(
                  _node.v_mut())
                  .l;
          cur_l = rest.get();
          continue;
        }
      }
    }
  }
  return std::move(*_root);
}
