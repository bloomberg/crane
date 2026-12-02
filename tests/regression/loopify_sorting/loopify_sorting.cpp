#include "loopify_sorting.h"

List<uint64_t> LoopifySorting::insert(uint64_t x, const List<uint64_t> &l) {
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

List<uint64_t> LoopifySorting::insertion_sort(const List<uint64_t> &l) {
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
      _result = insert(x, _result);
    }
  }
  return _result;
}

List<uint64_t>
LoopifySorting::merge_fuel(uint64_t fuel, const List<uint64_t> &l1,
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
    uint64_t f = fuel - 1;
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
          fuel = f;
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
          fuel = f;
          continue;
        }
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySorting::merge(const List<uint64_t> &l1,
                                     const List<uint64_t> &l2) {
  return merge_fuel(len_impl<uint64_t>(l1) + len_impl<uint64_t>(l2), l1, l2);
}

List<uint64_t> LoopifySorting::merge_sort_fuel(uint64_t fuel,
                                               const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of merge_sort_fuel.
  struct _call {
    List<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_first_merge_sort_fuel {
    uint64_t f;
    List<uint64_t> l2;
  };

  struct _after_second_merge_sort_fuel {
    List<uint64_t> merge_sort_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_merge_sort_fuel,
                              _after_second_merge_sort_fuel>;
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
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<uint64_t>::nil();
        } else {
          const auto &[_, l0] = std::get<List<uint64_t>::Cons>(l.v());
          auto &&_sv = *l0;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
            _result = std::move(l);
          } else {
            auto [l1, l2] = split<uint64_t>(l);
            _stack.emplace_back(_after_first_merge_sort_fuel{f, std::move(l2)});
            _stack.emplace_back(_call{std::move(l1), f});
          }
        }
      }
    } else if (std::holds_alternative<_after_first_merge_sort_fuel>(_popped)) {
      auto [f, l2] = std::move(std::get<_after_first_merge_sort_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_merge_sort_fuel{std::move(_result)});
      _stack.emplace_back(_call{std::move(l2), f});
    } else {
      auto [merge_sort_fuel_result] =
          std::move(std::get<_after_second_merge_sort_fuel>(_popped));
      _stack.pop_back();
      _result = merge(merge_sort_fuel_result, _result);
    }
  }
  return _result;
}

List<uint64_t> LoopifySorting::merge_sort(const List<uint64_t> &l) {
  return merge_sort_fuel(len_impl<uint64_t>(l), l);
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifySorting::partition(uint64_t pivot, const List<uint64_t> &l) {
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
      auto [lo, hi] = std::move(_result);
      if (x <= pivot) {
        _result = std::make_pair(List<uint64_t>::cons(x, std::move(lo)),
                                 std::move(hi));
      } else {
        _result = std::make_pair(std::move(lo),
                                 List<uint64_t>::cons(x, std::move(hi)));
      }
    }
  }
  return _result;
}

List<uint64_t> LoopifySorting::quicksort_fuel(uint64_t fuel,
                                              const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of quicksort_fuel.
  struct _call {
    List<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_first_quicksort_fuel {
    uint64_t f;
    uint64_t pivot;
    List<uint64_t> hi;
  };

  struct _after_second_quicksort_fuel {
    uint64_t pivot;
    List<uint64_t> quicksort_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_quicksort_fuel,
                              _after_second_quicksort_fuel>;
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
          auto &[pivot, rest] = std::get<List<uint64_t>::Cons>(l.v_mut());
          auto [lo, hi] = partition(pivot, *rest);
          _stack.emplace_back(
              _after_first_quicksort_fuel{f, pivot, std::move(hi)});
          _stack.emplace_back(_call{std::move(lo), f});
        }
      }
    } else if (std::holds_alternative<_after_first_quicksort_fuel>(_popped)) {
      auto [f, pivot, hi] =
          std::move(std::get<_after_first_quicksort_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_quicksort_fuel{pivot, std::move(_result)});
      _stack.emplace_back(_call{std::move(hi), f});
    } else {
      auto [pivot, quicksort_fuel_result] =
          std::move(std::get<_after_second_quicksort_fuel>(_popped));
      _stack.pop_back();
      _result = quicksort_fuel_result.app(
          List<uint64_t>::cons(pivot, std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> LoopifySorting::quicksort(const List<uint64_t> &l) {
  return quicksort_fuel(len_impl<uint64_t>(l), l);
}

bool LoopifySorting::is_sorted_aux(uint64_t prev, const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return true;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (prev <= x) {
        cur_l = xs.get();
        prev = x;
      } else {
        return false;
      }
    }
  }
}

bool LoopifySorting::is_sorted(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return true;
  } else {
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
    return is_sorted_aux(x, *xs);
  }
}

List<uint64_t> LoopifySorting::remove_duplicates(const List<uint64_t> &l) {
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
      const auto &[x, rest] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *rest;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x == y) {
          cur_l = rest.get();
          continue;
        }
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySorting::uniq_sorted_aux(uint64_t prev, bool seen,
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
      if (seen) {
        if (prev == x) {
          cur_l = xs.get();
          seen = true;
          prev = x;
          continue;
        } else {
          auto _cell = List<uint64_t>::Cons(x, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l = xs.get();
          seen = true;
          prev = x;
          continue;
        }
      } else {
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        seen = true;
        prev = x;
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySorting::uniq_sorted(const List<uint64_t> &l) {
  return uniq_sorted_aux(0, false, l);
}
