#include "loopify_search.h"

uint64_t
LoopifySearch::knapsack_fuel(uint64_t fuel, uint64_t capacity,
                             const List<std::pair<uint64_t, uint64_t>> &items) {
  // Explicit stack for the non-tail recursion of knapsack_fuel.
  struct _call {
    const List<std::pair<uint64_t, uint64_t>> *items;
    uint64_t capacity;
    uint64_t fuel;
  };

  struct _after_first_knapsack_fuel {
    uint64_t capacity;
    uint64_t f;
    const List<std::pair<uint64_t, uint64_t>> *rest;
    uint64_t weight;
    uint64_t value;
  };

  struct _after_second_knapsack_fuel {
    uint64_t capacity;
    uint64_t f;
    const List<std::pair<uint64_t, uint64_t>> *rest;
    uint64_t weight;
    uint64_t value;
    uint64_t knapsack_fuel_result;
  };

  struct _after_third_knapsack_fuel {
    uint64_t value;
  };

  using _frame =
      std::variant<_call, _after_first_knapsack_fuel,
                   _after_second_knapsack_fuel, _after_third_knapsack_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&items, capacity, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [items_ptr, capacity, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<std::pair<uint64_t, uint64_t>> &items = *items_ptr;
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
                items.v())) {
          _result = 0;
        } else {
          const auto &[p, rest] =
              std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(items.v());
          const auto &[weight, value] = p;
          if (!(capacity < weight)) {
            _stack.emplace_back(_after_first_knapsack_fuel{
                capacity, f, rest.get(), weight, value});
          }
          _stack.emplace_back(_call{rest.get(), capacity, f});
        }
      }
    } else if (std::holds_alternative<_after_first_knapsack_fuel>(_popped)) {
      auto [capacity, f, rest_ptr, weight, value] =
          std::move(std::get<_after_first_knapsack_fuel>(_popped));
      _stack.pop_back();
      const List<std::pair<uint64_t, uint64_t>> &rest = *rest_ptr;
      _stack.emplace_back(_after_second_knapsack_fuel{capacity, f, &rest,
                                                      weight, value, _result});
      _stack.emplace_back(
          _call{&rest, std::sub_sat<uint64_t>(capacity, weight), f});
    } else if (std::holds_alternative<_after_second_knapsack_fuel>(_popped)) {
      auto [capacity, f, rest_ptr, weight, value, knapsack_fuel_result] =
          std::move(std::get<_after_second_knapsack_fuel>(_popped));
      _stack.pop_back();
      const List<std::pair<uint64_t, uint64_t>> &rest = *rest_ptr;
      if (knapsack_fuel_result <= value + _result) {
        _stack.emplace_back(_after_third_knapsack_fuel{value});
        _stack.emplace_back(
            _call{&rest, std::sub_sat<uint64_t>(capacity, weight), f});
      } else {
        _stack.emplace_back(_call{&rest, capacity, f});
      }
    } else {
      auto [value] = std::move(std::get<_after_third_knapsack_fuel>(_popped));
      _stack.pop_back();
      _result = value + _result;
    }
  }
  return _result;
}

uint64_t
LoopifySearch::knapsack(uint64_t capacity,
                        const List<std::pair<uint64_t, uint64_t>> &items) {
  return knapsack_fuel(len_impl<std::pair<uint64_t, uint64_t>>(items), capacity,
                       items);
}

std::pair<uint64_t, uint64_t> LoopifySearch::majority(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of majority.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_majority {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_majority>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_majority{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_majority>(_popped));
      _stack.pop_back();
      auto [cand, count] = std::move(_result);
      if (x == cand) {
        _result = std::make_pair(cand, count + 1);
      } else if (0 < count) {
        _result = std::make_pair(cand, std::sub_sat(count, UINT64_C(1)));
      } else {
        _result = std::make_pair(x, UINT64_C(1));
      }
    }
  }
  return _result;
}

List<uint64_t>
LoopifySearch::longest_increasing_subseq(const List<uint64_t> &l) {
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
      const auto &[x, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *ys;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x < y) {
          auto _cell = List<uint64_t>::Cons(x, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l = ys.get();
          continue;
        }
        cur_l = ys.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifySearch::nth_impl(uint64_t n, const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return 0;
    } else {
      const auto &[_, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = xs.get();
      n = m;
    }
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(cur_l->v());
    return x;
  }
}

List<uint64_t> LoopifySearch::take_impl(uint64_t k, const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (k == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t m = k - 1;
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
      k = m;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySearch::drop_impl(uint64_t k, const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (k != 0) {
    uint64_t m = k - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return List<uint64_t>::nil();
    } else {
      const auto &[_, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = xs.get();
      k = m;
    }
  }
  return *cur_l;
}

bool LoopifySearch::binary_search_fuel(uint64_t fuel, uint64_t target,
                                       const List<uint64_t> &l) {
  // Tail recursion as a loop.
  List<uint64_t> cur_l = l;
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    uint64_t n = len_impl<uint64_t>(cur_l);
    if (n == 0) {
      return false;
    }
    uint64_t mid = n / 2;
    uint64_t mid_val = nth_impl(mid, cur_l);
    if (target == mid_val) {
      return true;
    }
    if (target < mid_val) {
      cur_l = take_impl(mid, cur_l);
    } else {
      cur_l = drop_impl(mid + 1, cur_l);
    }
    fuel = f;
  }
  return false;
}

bool LoopifySearch::binary_search(uint64_t target, const List<uint64_t> &l) {
  return binary_search_fuel(len_impl<uint64_t>(l), target, l);
}

List<uint64_t> LoopifySearch::longest_run_aux(List<uint64_t> current_run,
                                              List<uint64_t> best_run,
                                              const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  List<uint64_t> cur_best_run = std::move(best_run);
  List<uint64_t> cur_current_run = std::move(current_run);
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      if (len_impl<uint64_t>(cur_current_run) <=
          len_impl<uint64_t>(cur_best_run)) {
        return cur_best_run;
      }
      return cur_current_run;
    } else {
      const auto &[x, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *ys;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        List<uint64_t> new_run =
            List<uint64_t>::cons(x, std::move(cur_current_run));
        if (len_impl<uint64_t>(new_run) <= len_impl<uint64_t>(cur_best_run)) {
          return cur_best_run;
        }
        return new_run;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x == y) {
          cur_l = ys.get();
          cur_current_run = List<uint64_t>::cons(x, std::move(cur_current_run));
        } else {
          List<uint64_t> new_run =
              List<uint64_t>::cons(x, std::move(cur_current_run));
          List<uint64_t> new_best;
          if (len_impl<uint64_t>(new_run) <= len_impl<uint64_t>(cur_best_run)) {
            new_best = std::move(cur_best_run);
          } else {
            new_best = std::move(new_run);
          }
          cur_l = ys.get();
          cur_best_run = std::move(new_best);
          cur_current_run = List<uint64_t>::nil();
        }
      }
    }
  }
}

List<uint64_t> LoopifySearch::longest_run(const List<uint64_t> &l) {
  return longest_run_aux(List<uint64_t>::nil(), List<uint64_t>::nil(), l);
}

uint64_t LoopifySearch::collatz_fuel(uint64_t fuel, uint64_t n) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  while (fuel != 0) {
    uint64_t f = fuel - 1;
    if (n == 1) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    }
    if (n % 2 == 0) {
      ++_pending;
      n = n / 2;
    } else {
      ++_pending;
      n = 3 * n + 1;
    }
    fuel = f;
  }
  uint64_t _result = 0;
  while (_pending != 0) {
    ++_result;
    --_pending;
  }
  return _result;
}

uint64_t LoopifySearch::collatz(uint64_t n) { return collatz_fuel(1000, n); }

List<uint64_t> LoopifySearch::lis(const List<uint64_t> &l) {
  return longest_increasing_subseq(l);
}

bool LoopifySearch::subset_sum_fuel(uint64_t fuel, uint64_t target,
                                    const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of subset_sum_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t target;
    uint64_t fuel;
  };

  struct _after_first_subset_sum_fuel {
    uint64_t target;
    uint64_t f;
    uint64_t x;
    const List<uint64_t> *xs;
  };

  using _frame = std::variant<_call, _after_first_subset_sum_fuel>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, target, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, target, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (fuel == 0) {
        _result = false;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = target == UINT64_C(0);
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(
              _after_first_subset_sum_fuel{target, f, x, xs.get()});
          _stack.emplace_back(_call{xs.get(), target, f});
        }
      }
    } else {
      auto [target, f, x, xs_ptr] =
          std::move(std::get<_after_first_subset_sum_fuel>(_popped));
      _stack.pop_back();
      const List<uint64_t> &xs = *xs_ptr;
      bool without = _result;
      if (without) {
        _result = true;
      } else if (x <= target) {
        _stack.emplace_back(_call{&xs, std::sub_sat<uint64_t>(target, x), f});
      } else {
        _result = false;
      }
    }
  }
  return _result;
}

bool LoopifySearch::subset_sum(uint64_t target, const List<uint64_t> &l) {
  return subset_sum_fuel(len_impl<uint64_t>(l) + 1, target, l);
}

List<uint64_t> LoopifySearch::sieve_fuel(uint64_t fuel,
                                         const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  List<uint64_t> cur_l = l;
  while (true) {
    if (fuel == 0) {
      auto _value = cur_l;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
      const List<uint64_t> &xs_value = *xs;
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = filter_impl(
          [=](uint64_t y) { return !((x != 0 ? y % x : y) == UINT64_C(0)); },
          xs_value);
      fuel = f;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySearch::sieve(const List<uint64_t> &l) {
  return sieve_fuel(len_impl<uint64_t>(l), l);
}

bool LoopifySearch::elem_impl(uint64_t x, const List<uint64_t> &l) {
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

List<uint64_t> LoopifySearch::nub_fuel(uint64_t fuel, const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (fuel == 0) {
      auto _value = *cur_l;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (elem_impl(x, *xs)) {
        cur_l = xs.get();
        fuel = f;
        continue;
      }
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      fuel = f;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySearch::nub(const List<uint64_t> &l) {
  return nub_fuel(len_impl<uint64_t>(l), l);
}

List<uint64_t> LoopifySearch::remove_duplicates_fuel(uint64_t fuel,
                                                     const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  List<uint64_t> cur_l = l;
  while (true) {
    if (fuel == 0) {
      auto _value = cur_l;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l.v());
      const List<uint64_t> &xs_value = *xs;
      if (elem_impl(x, xs_value)) {
        cur_l = List<uint64_t>(xs_value);
        fuel = f;
        continue;
      }
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = filter_impl([=](uint64_t y) { return !(x == y); }, xs_value);
      fuel = f;
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySearch::remove_duplicates(const List<uint64_t> &l) {
  return remove_duplicates_fuel(len_impl<uint64_t>(l), l);
}

List<uint64_t> LoopifySearch::quicksort_fuel(uint64_t fuel,
                                             const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of quicksort_fuel.
  struct _call {
    List<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_first_quicksort_fuel {
    uint64_t f;
    uint64_t x;
    List<uint64_t> greater;
  };

  struct _after_second_quicksort_fuel {
    uint64_t x;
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
          auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v_mut());
          const List<uint64_t> &xs_value = *xs;
          List<uint64_t> smaller =
              filter_impl([=](uint64_t y) { return y < x; }, xs_value);
          _stack.emplace_back(_after_first_quicksort_fuel{
              f, x, filter_impl([=](uint64_t y) { return x <= y; }, xs_value)});
          _stack.emplace_back(_call{std::move(smaller), f});
        }
      }
    } else if (std::holds_alternative<_after_first_quicksort_fuel>(_popped)) {
      auto [f, x, greater] =
          std::move(std::get<_after_first_quicksort_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_quicksort_fuel{x, std::move(_result)});
      _stack.emplace_back(_call{std::move(greater), f});
    } else {
      auto [x, quicksort_fuel_result] =
          std::move(std::get<_after_second_quicksort_fuel>(_popped));
      _stack.pop_back();
      _result = quicksort_fuel_result.app(
          List<uint64_t>::cons(x, std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> LoopifySearch::quicksort(const List<uint64_t> &l) {
  return quicksort_fuel(len_impl<uint64_t>(l), l);
}

std::pair<List<uint64_t>, List<uint64_t>>
LoopifySearch::split_list(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of split_list.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_split_list {
    uint64_t x;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_split_list>;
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
        const auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v());
        auto &&_sv0 = *l0;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
          _result =
              std::make_pair(List<uint64_t>::cons(x, List<uint64_t>::nil()),
                             List<uint64_t>::nil());
        } else {
          const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
          _stack.emplace_back(_after_split_list{x, y});
          _stack.emplace_back(_call{rest.get()});
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_split_list>(_popped));
      _stack.pop_back();
      auto [a, b] = std::move(_result);
      _result = std::make_pair(List<uint64_t>::cons(x, std::move(a)),
                               List<uint64_t>::cons(y, std::move(b)));
    }
  }
  return _result;
}

List<uint64_t>
LoopifySearch::merge_sorted_fuel(uint64_t fuel, const List<uint64_t> &l1,
                                 List<uint64_t> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  List<uint64_t> cur_l2 = std::move(l2);
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (fuel == 0) {
      auto _value = cur_l1->app(std::move(cur_l2));
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = std::move(cur_l2);
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2.v())) {
        auto _value = *cur_l1;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2.v());
        if (x <= y) {
          auto _cell = List<uint64_t>::Cons(x, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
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
          cur_l2 = List<uint64_t>(*ys);
          cur_l1 = &*cur_l1;
          fuel = f;
          continue;
        }
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySearch::merge_sorted(const List<uint64_t> &l1,
                                           List<uint64_t> l2) {
  return merge_sorted_fuel(len_impl<uint64_t>(l1) + len_impl<uint64_t>(l2), l1,
                           l2);
}

List<uint64_t> LoopifySearch::merge_sort_fuel(uint64_t fuel,
                                              const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of merge_sort_fuel.
  struct _call {
    List<uint64_t> l;
    uint64_t fuel;
  };

  struct _after_first_merge_sort_fuel {
    uint64_t f;
    List<uint64_t> b;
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
            auto [a, b] = split_list(l);
            _stack.emplace_back(_after_first_merge_sort_fuel{f, std::move(b)});
            _stack.emplace_back(_call{std::move(a), f});
          }
        }
      }
    } else if (std::holds_alternative<_after_first_merge_sort_fuel>(_popped)) {
      auto [f, b] = std::move(std::get<_after_first_merge_sort_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_merge_sort_fuel{std::move(_result)});
      _stack.emplace_back(_call{std::move(b), f});
    } else {
      auto [merge_sort_fuel_result] =
          std::move(std::get<_after_second_merge_sort_fuel>(_popped));
      _stack.pop_back();
      _result = merge_sorted(merge_sort_fuel_result, std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifySearch::merge_sort(const List<uint64_t> &l) {
  return merge_sort_fuel(len_impl<uint64_t>(l), l);
}

List<uint64_t> LoopifySearch::remove_first(uint64_t x,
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

List<List<uint64_t>> LoopifySearch::map_cons(uint64_t x,
                                             const List<List<uint64_t>> &lsts) {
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
      const auto &[lst, rest] =
          std::get<List<List<uint64_t>>::Cons>(cur_lsts->v());
      auto _cell =
          List<List<uint64_t>>::Cons(List<uint64_t>::cons(x, lst), nullptr);
      List<List<uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
      cur_lsts = rest.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifySearch::perms_choices_fuel(uint64_t fuel, const List<uint64_t> &choices,
                                  const List<uint64_t> &orig) {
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
          List<uint64_t> remaining = remove_first(x, orig);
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

List<List<uint64_t>> LoopifySearch::permutations_fuel(uint64_t fuel,
                                                      const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                      List<List<uint64_t>>::nil());
  } else {
    return perms_choices_fuel(fuel, l, l);
  }
}

List<List<uint64_t>> LoopifySearch::permutations(const List<uint64_t> &l) {
  return permutations_fuel(len_impl<uint64_t>(l) + 1, l);
}

std::optional<uint64_t>
LoopifySearch::linear_search_aux(uint64_t x, const List<uint64_t> &l,
                                 uint64_t idx) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return std::optional<uint64_t>();
    } else {
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x == y) {
        return std::make_optional<uint64_t>(idx);
      }
      ++idx;
      cur_l = ys.get();
    }
  }
}

std::optional<uint64_t> LoopifySearch::linear_search(uint64_t x,
                                                     const List<uint64_t> &l) {
  return linear_search_aux(x, l, 0);
}

List<uint64_t>
LoopifySearch::all_indices_aux(uint64_t x, const List<uint64_t> &l,
                               uint64_t idx) {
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
        auto _cell = List<uint64_t>::Cons(idx, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        ++idx;
        cur_l = ys.get();
        continue;
      }
      ++idx;
      cur_l = ys.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifySearch::all_indices(uint64_t x, const List<uint64_t> &l) {
  return all_indices_aux(x, l, 0);
}

uint64_t LoopifySearch::min_element(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of min_element.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_min_element {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_min_element>;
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
          _stack.emplace_back(_after_min_element{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_min_element>(_popped));
      _stack.pop_back();
      uint64_t min_rest = _result;
      if (x <= min_rest) {
        _result = x;
      } else {
        _result = min_rest;
      }
    }
  }
  return _result;
}
