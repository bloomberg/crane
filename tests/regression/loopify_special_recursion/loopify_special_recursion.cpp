#include "loopify_special_recursion.h"

List<uint64_t>
LoopifySpecialRecursion::process_twice_fuel(uint64_t fuel,
                                            const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of process_twice_fuel.
  struct _call {
    List<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_first_process_twice_fuel {
    uint64_t fuel_;
    uint64_t x;
  };

  struct _after_second_process_twice_fuel {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_first_process_twice_fuel,
                              _after_second_process_twice_fuel>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t fuel_ = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
          _result = List<uint64_t>::nil();
        } else {
          auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v_mut());
          _stack.emplace_back(_after_first_process_twice_fuel{fuel_, x});
          _stack.emplace_back(_call{*xs, fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_process_twice_fuel>(_popped)) {
      auto [fuel_, x] =
          std::move(std::get<_after_first_process_twice_fuel>(_popped));
      _stack.pop_back();
      List<uint64_t> first = std::move(_result);
      _stack.emplace_back(_after_second_process_twice_fuel{x});
      _stack.emplace_back(_call{std::move(first), fuel_});
    } else {
      auto [x] = std::move(std::get<_after_second_process_twice_fuel>(_popped));
      _stack.pop_back();
      List<uint64_t> second = std::move(_result);
      _result = List<uint64_t>::cons(x, std::move(second));
    }
  }
  return _result;
}

List<uint64_t> LoopifySpecialRecursion::process_twice(const List<uint64_t> &l) {
  return process_twice_fuel(l.length() * l.length(), l);
}

List<uint64_t> LoopifySpecialRecursion::double_append(const List<uint64_t> &l1,
                                                      List<uint64_t> l2) {
  // Explicit stack for the non-tail recursion of double_append.
  struct _call {
    const List<uint64_t> *l1;
  };

  struct _after_double_append {
    uint64_t h;
  };

  using _frame = std::variant<_call, _after_double_append>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l1_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l1 = *l1_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
        _result = l2;
      } else {
        const auto &[h, t] = std::get<List<uint64_t>::Cons>(l1.v());
        _stack.emplace_back(_after_double_append{h});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [h] = std::move(std::get<_after_double_append>(_popped));
      _stack.pop_back();
      List<uint64_t> rest = std::move(_result);
      _result = List<uint64_t>::cons(h, rest.app(rest));
    }
  }
  return _result;
}

List<uint64_t>
LoopifySpecialRecursion::remove_if_sum_even(const List<uint64_t> &l) {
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
      uint64_t next_val = [&]() {
        auto &&_sv0 = *xs;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
          return UINT64_C(0);
        } else {
          const auto &[h, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
          return h;
        }
      }();
      if ((x + next_val) % 2 == 0) {
        cur_l = xs.get();
        continue;
      }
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
  return std::move(*_root);
}

List<uint64_t>
LoopifySpecialRecursion::reverse_insert(uint64_t x, const List<uint64_t> &l) {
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
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (y < x) {
        auto _cell = List<uint64_t>::Cons(y, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = ys.get();
        continue;
      } else {
        auto _value = List<uint64_t>::cons(x, crane::shared_child(cur_l));
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySpecialRecursion::collect_sorted(
    const LoopifySpecialRecursion::tree &t) {
  // Explicit stack for the non-tail recursion of collect_sorted.
  struct _call {
    const LoopifySpecialRecursion::tree *t;
  };

  struct _after_first_collect_sorted {
    uint64_t x;
    const LoopifySpecialRecursion::tree *r;
  };

  struct _after_second_collect_sorted {
    uint64_t x;
    List<uint64_t> collect_sorted_l;
  };

  using _frame = std::variant<_call, _after_first_collect_sorted,
                              _after_second_collect_sorted>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifySpecialRecursion::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifySpecialRecursion::tree::Leaf>(t.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[l, x, r] =
            std::get<LoopifySpecialRecursion::tree::Node>(t.v());
        _stack.emplace_back(_after_first_collect_sorted{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_collect_sorted>(_popped)) {
      auto [x, r_ptr] =
          std::move(std::get<_after_first_collect_sorted>(_popped));
      _stack.pop_back();
      const LoopifySpecialRecursion::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_collect_sorted{x, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, collect_sorted_l] =
          std::move(std::get<_after_second_collect_sorted>(_popped));
      _stack.pop_back();
      _result =
          collect_sorted_l.app(List<uint64_t>::cons(x, std::move(_result)));
    }
  }
  return _result;
}

uint64_t LoopifySpecialRecursion::sum_odd_indices_aux(const List<uint64_t> &l,
                                                      uint64_t idx) {
  // Explicit stack for the non-tail recursion of sum_odd_indices_aux.
  struct _call {
    uint64_t idx;
    const List<uint64_t> *l;
  };

  struct _after_sum_odd_indices_aux {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_odd_indices_aux>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{idx, &l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [idx, l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        if (idx % UINT64_C(2) == UINT64_C(1)) {
          _stack.emplace_back(_after_sum_odd_indices_aux{x});
        }
        _stack.emplace_back(_call{idx + UINT64_C(1), xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_odd_indices_aux>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t LoopifySpecialRecursion::sum_odd_indices(const List<uint64_t> &l) {
  return sum_odd_indices_aux(l, 0);
}

uint64_t LoopifySpecialRecursion::categorize_by(uint64_t k,
                                                const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of categorize_by.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_categorize_by {};

  struct _after_categorize_by_in_true {};

  struct _after_categorize_by_in_false {};

  using _frame =
      std::variant<_call, _after_categorize_by, _after_categorize_by_in_true,
                   _after_categorize_by_in_false>;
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
        if (k < x) {
          _stack.emplace_back(_after_categorize_by{});
        } else if (x == k) {
          _stack.emplace_back(_after_categorize_by_in_true{});
        } else {
          _stack.emplace_back(_after_categorize_by_in_false{});
        }
        _stack.emplace_back(_call{xs.get()});
      }
    } else if (std::holds_alternative<_after_categorize_by>(_popped)) {
      _stack.pop_back();
      _result = 3 + _result;
    } else if (std::holds_alternative<_after_categorize_by_in_true>(_popped)) {
      _stack.pop_back();
      _result = 2 + _result;
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}

List<uint64_t> LoopifySpecialRecursion::between(uint64_t lo, uint64_t hi,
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
      if (lo <= x) {
        if (x <= hi) {
          auto _cell = List<uint64_t>::Cons(x, nullptr);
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
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t>
LoopifySpecialRecursion::merge_levels(const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of merge_levels.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_merge_levels {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _after_merge_levels>;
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
        _stack.emplace_back(_after_merge_levels{l});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [l] = std::move(std::get<_after_merge_levels>(_popped));
      _stack.pop_back();
      _result = l.app(std::move(_result));
    }
  }
  return _result;
}
