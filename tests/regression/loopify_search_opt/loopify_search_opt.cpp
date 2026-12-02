#include "loopify_search_opt.h"

List<uint64_t> LoopifySearchOpt::lis(const List<uint64_t> &l) {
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
      auto &&_sv0 = *xs;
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
          cur_l = xs.get();
          continue;
        }
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t>
LoopifySearchOpt::longest_run_fuel(uint64_t fuel, const List<uint64_t> &current,
                                   List<uint64_t> best,
                                   const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  List<uint64_t> cur_best = std::move(best);
  List<uint64_t> cur_current = current;
  while (fuel != 0) {
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      uint64_t len_curr = cur_current.length();
      uint64_t len_best = cur_best.length();
      if (len_best < len_curr) {
        return cur_current;
      }
      return cur_best;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_current.v())) {
        cur_l = xs.get();
        cur_current = List<uint64_t>::cons(x, List<uint64_t>::nil());
        fuel = fuel_;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(cur_current.v());
        if (x == y) {
          cur_l = xs.get();
          cur_current = List<uint64_t>::cons(x, std::move(cur_current));
        } else {
          uint64_t len_curr = cur_current.length();
          uint64_t len_best = cur_best.length();
          List<uint64_t> new_best;
          if (len_best < len_curr) {
            new_best = cur_current;
          } else {
            new_best = std::move(cur_best);
          }
          cur_l = xs.get();
          cur_best = std::move(new_best);
          cur_current = List<uint64_t>::cons(x, List<uint64_t>::nil());
        }
        fuel = fuel_;
      }
    }
  }
  return cur_best;
}

List<uint64_t> LoopifySearchOpt::longest_run(const List<uint64_t> &l) {
  return longest_run_fuel(l.length(), List<uint64_t>::nil(),
                          List<uint64_t>::nil(), l);
}

uint64_t LoopifySearchOpt::knapsack_fuel(
    uint64_t fuel, uint64_t capacity,
    const List<std::pair<uint64_t, uint64_t>> &items) {
  // Explicit stack for the non-tail recursion of knapsack_fuel.
  struct _call {
    const List<std::pair<uint64_t, uint64_t>> *items;
    uint64_t capacity;
    uint64_t fuel;
  };

  struct _after_first_knapsack_fuel {
    uint64_t capacity;
    uint64_t fuel_;
    const List<std::pair<uint64_t, uint64_t>> *rest;
    uint64_t weight;
    uint64_t value;
  };

  struct _after_second_knapsack_fuel {
    uint64_t value;
    uint64_t knapsack_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_knapsack_fuel,
                              _after_second_knapsack_fuel>;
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
        uint64_t fuel_ = fuel - 1;
        if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
                items.v())) {
          _result = 0;
        } else {
          const auto &[p, rest] =
              std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(items.v());
          const auto &[weight, value] = p;
          if (!(capacity < weight)) {
            _stack.emplace_back(_after_first_knapsack_fuel{
                capacity, fuel_, rest.get(), weight, value});
          }
          _stack.emplace_back(_call{rest.get(), capacity, fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_knapsack_fuel>(_popped)) {
      auto [capacity, fuel_, rest_ptr, weight, value] =
          std::move(std::get<_after_first_knapsack_fuel>(_popped));
      _stack.pop_back();
      const List<std::pair<uint64_t, uint64_t>> &rest = *rest_ptr;
      _stack.emplace_back(_after_second_knapsack_fuel{value, _result});
      _stack.emplace_back(
          _call{&rest, std::sub_sat<uint64_t>(capacity, weight), fuel_});
    } else {
      auto [value, knapsack_fuel_result] =
          std::move(std::get<_after_second_knapsack_fuel>(_popped));
      _stack.pop_back();
      _result = std::max(knapsack_fuel_result, value + _result);
    }
  }
  return _result;
}

uint64_t
LoopifySearchOpt::knapsack(uint64_t capacity,
                           const List<std::pair<uint64_t, uint64_t>> &items) {
  return knapsack_fuel(items.length() * capacity, capacity, items);
}

bool LoopifySearchOpt::subset_sum_fuel(uint64_t fuel, uint64_t target,
                                       const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of subset_sum_fuel.
  struct _call {
    const List<uint64_t> *l;
    uint64_t target;
    uint64_t fuel;
  };

  struct _after_first_subset_sum_fuel {
    uint64_t target;
    uint64_t fuel_;
    uint64_t x;
    const List<uint64_t> *xs;
  };

  struct _after_second_subset_sum_fuel {
    bool subset_sum_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_subset_sum_fuel,
                              _after_second_subset_sum_fuel>;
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
        uint64_t fuel_ = fuel - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = target == UINT64_C(0);
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (!(target < x)) {
            _stack.emplace_back(
                _after_first_subset_sum_fuel{target, fuel_, x, xs.get()});
          }
          _stack.emplace_back(_call{xs.get(), target, fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_subset_sum_fuel>(_popped)) {
      auto [target, fuel_, x, xs_ptr] =
          std::move(std::get<_after_first_subset_sum_fuel>(_popped));
      _stack.pop_back();
      const List<uint64_t> &xs = *xs_ptr;
      _stack.emplace_back(_after_second_subset_sum_fuel{_result});
      _stack.emplace_back(_call{&xs, std::sub_sat<uint64_t>(target, x), fuel_});
    } else {
      auto [subset_sum_fuel_result] =
          std::move(std::get<_after_second_subset_sum_fuel>(_popped));
      _stack.pop_back();
      _result = subset_sum_fuel_result || _result;
    }
  }
  return _result;
}

bool LoopifySearchOpt::subset_sum(uint64_t target, const List<uint64_t> &l) {
  return subset_sum_fuel(l.length() * target, target, l);
}

std::pair<uint64_t, uint64_t>
LoopifySearchOpt::majority(const List<uint64_t> &l) {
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

bool LoopifySearchOpt::binary_search_fuel(uint64_t fuel, uint64_t target,
                                          const List<uint64_t> &l) {
  // Tail recursion as a loop.
  List<uint64_t> cur_l = l;
  while (fuel != 0) {
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
      return false;
    } else {
      uint64_t len = cur_l.length();
      if (len <= 1) {
        if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
          return false;
        } else {
          const auto &[x, l0] = std::get<List<uint64_t>::Cons>(cur_l.v());
          auto &&_sv = *l0;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
            return x == target;
          } else {
            return false;
          }
        }
      } else {
        uint64_t mid = len / 2;
        uint64_t mid_val;
        auto nth = [&](const List<uint64_t> &xs) -> uint64_t {
          // Tail recursion as a loop.
          const List<uint64_t> *cur_xs = &xs;
          uint64_t cur_n = mid;
          while (cur_n != 0) {
            uint64_t n_ = cur_n - 1;
            if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
              return 0;
            } else {
              const auto &[_, ys] = std::get<List<uint64_t>::Cons>(cur_xs->v());
              cur_xs = ys.get();
              cur_n = n_;
            }
          }
          if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
            return 0;
          } else {
            const auto &[y, _] = std::get<List<uint64_t>::Cons>(cur_xs->v());
            return y;
          }
        };
        mid_val = nth(cur_l);
        List<uint64_t> left;
        auto take =
            [&](uint64_t n, const List<uint64_t> &xs) -> List<uint64_t> {
              // Explicit stack for the non-tail recursion of take.
              struct _call {
                const List<uint64_t> *xs;
                uint64_t n;
              };

              struct _after_take {
                uint64_t y;
              };

              using _frame = std::variant<_call, _after_take>;
              List<uint64_t> _result{};
              crane::small_vector<_frame> _stack;
              _stack.emplace_back(_call{&xs, n});
              while (!_stack.empty()) {
                _frame &_popped = _stack.back();
                if (std::holds_alternative<_call>(_popped)) {
                  auto [xs_ptr, n] = std::move(std::get<_call>(_popped));
                  _stack.pop_back();
                  const List<uint64_t> &xs = *xs_ptr;
                  if (n == 0) {
                    _result = List<uint64_t>::nil();
                  } else {
                    uint64_t n_ = n - 1;
                    if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
                      _result = List<uint64_t>::nil();
                    } else {
                      const auto &[y, ys] =
                          std::get<List<uint64_t>::Cons>(xs.v());
                      _stack.emplace_back(_after_take{y});
                      _stack.emplace_back(_call{ys.get(), n_});
                    }
                  }
                } else {
                  auto [y] = std::move(std::get<_after_take>(_popped));
                  _stack.pop_back();
                  _result = List<uint64_t>::cons(y, std::move(_result));
                }
              }
              return _result;
            };
        left = take(mid, cur_l);
        List<uint64_t> right;
        auto drop = [](uint64_t n, const List<uint64_t> &xs) -> List<uint64_t> {
          // Tail recursion as a loop.
          const List<uint64_t> *cur_xs = &xs;
          while (n != 0) {
            uint64_t n_ = n - 1;
            if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
              return List<uint64_t>::nil();
            } else {
              const auto &[_, ys] = std::get<List<uint64_t>::Cons>(cur_xs->v());
              cur_xs = ys.get();
              n = n_;
            }
          }
          return *cur_xs;
        };
        right = drop(mid + 1, cur_l);
        if (target < mid_val) {
          cur_l = std::move(left);
          fuel = fuel_;
        } else if (mid_val < target) {
          cur_l = std::move(right);
          fuel = fuel_;
        } else {
          return true;
        }
      }
    }
  }
  return false;
}

bool LoopifySearchOpt::binary_search(uint64_t target, const List<uint64_t> &l) {
  return binary_search_fuel(l.length(), target, l);
}
