#include "loopify_comparators.h"

uint64_t LoopifyComparators::maximum_by(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of maximum_by.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_maximum_by {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_maximum_by>;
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
        auto &&_sv = *xs;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
          _result = std::move(x);
        } else {
          _stack.emplace_back(_after_maximum_by{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_maximum_by>(_popped));
      _stack.pop_back();
      uint64_t m = _result;
      if (m < x) {
        _result = x;
      } else {
        _result = m;
      }
    }
  }
  return _result;
}

uint64_t LoopifyComparators::minimum_by(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of minimum_by.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_minimum_by {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_minimum_by>;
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
        auto &&_sv = *xs;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
          _result = std::move(x);
        } else {
          _stack.emplace_back(_after_minimum_by{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_minimum_by>(_popped));
      _stack.pop_back();
      uint64_t m = _result;
      if (x < m) {
        _result = x;
      } else {
        _result = m;
      }
    }
  }
  return _result;
}

List<uint64_t>
LoopifyComparators::merge_by_fuel(uint64_t fuel, const List<uint64_t> &l1,
                                  const List<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (fuel == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = *cur_l2;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
        auto _value = *cur_l1;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
        if (x <= y) {
          auto _cell = List<uint64_t>::Cons(x, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l2 = &*cur_l2;
          cur_l1 = xs.get();
          fuel = fuel_;
          continue;
        } else {
          auto _cell = List<uint64_t>::Cons(y, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l2 = ys.get();
          cur_l1 = &*cur_l1;
          fuel = fuel_;
          continue;
        }
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyComparators::merge_by(const List<uint64_t> &l1,
                                            const List<uint64_t> &l2) {
  uint64_t len1 = l1.length();
  uint64_t len2 = l2.length();
  return merge_by_fuel(len1 + len2, l1, l2);
}

List<uint64_t> LoopifyComparators::insert_sorted(uint64_t x,
                                                 const List<uint64_t> &l) {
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
      if (x <= h) {
        auto _value = List<uint64_t>::cons(x, crane::shared_child(cur_l));
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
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

List<uint64_t> LoopifyComparators::insertion_sort(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of insertion_sort.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_insertion_sort {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_insertion_sort>;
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
        _stack.emplace_back(_after_insertion_sort{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_insertion_sort>(_popped));
      _stack.pop_back();
      _result = insert_sorted(x, _result);
    }
  }
  return _result;
}

bool LoopifyComparators::is_sorted_fuel(uint64_t fuel,
                                        const List<uint64_t> &l) {
  // Tail recursion as a loop.
  List<uint64_t> cur_l = l;
  while (fuel != 0) {
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      return true;
    } else {
      const auto &[x, l0] = std::get<List<uint64_t>::Cons>(cur_l.v());
      auto &&_sv0 = *l0;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        return true;
      } else {
        const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x <= y) {
          cur_l = List<uint64_t>::cons(y, crane::shared_child(rest));
          fuel = fuel_;
        } else {
          return false;
        }
      }
    }
  }
  return true;
}

bool LoopifyComparators::is_sorted(const List<uint64_t> &l) {
  uint64_t len = l.length();
  return is_sorted_fuel(len, l);
}
