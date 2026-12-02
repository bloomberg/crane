#include "loopify_pairs.h"

std::pair<LoopifyPairs::list<uint64_t>, LoopifyPairs::list<uint64_t>>
LoopifyPairs::unzip(const LoopifyPairs::list<std::pair<uint64_t,
                                                       uint64_t>> &l) {
  // Explicit stack for the non-tail recursion of unzip.
  struct _call {
    const LoopifyPairs::list<std::pair<uint64_t, uint64_t>> *l;
  };

  struct _after_unzip {
    uint64_t x;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_unzip>;
  std::pair<LoopifyPairs::list<uint64_t>,
            LoopifyPairs::list<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyPairs::list<std::pair<uint64_t, uint64_t>> &l = *l_ptr;
      if (std::holds_alternative<
              LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Nil>(l.v())) {
        _result = std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil());
      } else {
        const auto &[p, rest] =
            std::get<LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Cons>(
                l.v());
        const auto &[x, y] = p;
        _stack.emplace_back(_after_unzip{x, y});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [x, y] = std::move(std::get<_after_unzip>(_popped));
      _stack.pop_back();
      auto [xs, ys] = std::move(_result);
      _result = std::make_pair(list<uint64_t>::cons(x, std::move(xs)),
                               list<uint64_t>::cons(y, std::move(ys)));
    }
  }
  return _result;
}

std::pair<LoopifyPairs::list<uint64_t>,
          std::pair<LoopifyPairs::list<uint64_t>, LoopifyPairs::list<uint64_t>>>
LoopifyPairs::partition3(uint64_t pivot,
                         const LoopifyPairs::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of partition3.
  struct _call {
    const LoopifyPairs::list<uint64_t> *l;
  };

  struct _after_partition3 {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_partition3>;
  std::pair<
      LoopifyPairs::list<uint64_t>,
      std::pair<LoopifyPairs::list<uint64_t>,
                LoopifyPairs::list<uint64_t>>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyPairs::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyPairs::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(
            list<uint64_t>::nil(),
            std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil()));
      } else {
        const auto &[x, xs] =
            std::get<LoopifyPairs::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_partition3{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_partition3>(_popped));
      _stack.pop_back();
      auto [lt, p] = std::move(_result);
      auto [eq, gt] = std::move(p);
      if (x < pivot) {
        _result = std::make_pair(list<uint64_t>::cons(x, std::move(lt)),
                                 std::make_pair(std::move(eq), std::move(gt)));
      } else if (x == pivot) {
        _result = std::make_pair(
            std::move(lt),
            std::make_pair(list<uint64_t>::cons(x, std::move(eq)),
                           std::move(gt)));
      } else {
        _result = std::make_pair(
            std::move(lt), std::make_pair(std::move(eq), list<uint64_t>::cons(
                                                             x,
                                                             std::move(gt))));
      }
    }
  }
  return _result;
}

std::pair<uint64_t, uint64_t>
LoopifyPairs::min_max(const LoopifyPairs::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of min_max.
  struct _call {
    const LoopifyPairs::list<uint64_t> *l;
  };

  struct _after_min_max {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_min_max>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyPairs::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyPairs::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, xs] =
            std::get<LoopifyPairs::list<uint64_t>::Cons>(l.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<LoopifyPairs::list<uint64_t>::Nil>(_sv.v())) {
          _result = std::make_pair(x, x);
        } else {
          _stack.emplace_back(_after_min_max{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_min_max>(_popped));
      _stack.pop_back();
      auto [mn, mx] = std::move(_result);
      _result = std::make_pair(x <= mn ? x : mn, mx <= x ? x : mx);
    }
  }
  return _result;
}

std::pair<uint64_t, uint64_t>
LoopifyPairs::sum_and_count(const LoopifyPairs::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_and_count.
  struct _call {
    const LoopifyPairs::list<uint64_t> *l;
  };

  struct _after_sum_and_count {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_and_count>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyPairs::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyPairs::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, xs] =
            std::get<LoopifyPairs::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_sum_and_count{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_and_count>(_popped));
      _stack.pop_back();
      auto [s, c] = std::move(_result);
      _result = std::make_pair(x + s, c + 1);
    }
  }
  return _result;
}

std::pair<uint64_t, std::pair<uint64_t, uint64_t>>
LoopifyPairs::sum_prod_count(const LoopifyPairs::list<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_prod_count.
  struct _call {
    const LoopifyPairs::list<uint64_t> *l;
  };

  struct _after_sum_prod_count {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_prod_count>;
  std::pair<uint64_t, std::pair<uint64_t, uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyPairs::list<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<LoopifyPairs::list<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0),
                                 std::make_pair(UINT64_C(1), UINT64_C(0)));
      } else {
        const auto &[x, xs] =
            std::get<LoopifyPairs::list<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_sum_prod_count{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_prod_count>(_popped));
      _stack.pop_back();
      auto [s, p0] = std::move(_result);
      const auto &[p, c] = p0;
      _result = std::make_pair(x + s, std::make_pair(x * p, c + 1));
    }
  }
  return _result;
}

LoopifyPairs::list<uint64_t> LoopifyPairs::lookup_all(
    uint64_t key, const LoopifyPairs::list<std::pair<uint64_t, uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyPairs::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyPairs::list<uint64_t>> *_write = nullptr;
  const LoopifyPairs::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyPairs::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[p, xs] =
          std::get<LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Cons>(
              cur_l->v());
      const auto &[k, v] = p;
      if (k == key) {
        auto _cell = LoopifyPairs::list<uint64_t>::Cons(v, nullptr);
        LoopifyPairs::list<uint64_t> &_node =
            _write ? *(*_write = std::make_shared<LoopifyPairs::list<uint64_t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<LoopifyPairs::list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

LoopifyPairs::list<std::pair<uint64_t, uint64_t>> LoopifyPairs::swap_pairs(
    const LoopifyPairs::list<std::pair<uint64_t, uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyPairs::list<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<LoopifyPairs::list<std::pair<uint64_t, uint64_t>>> *_write =
      nullptr;
  const LoopifyPairs::list<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Nil>(cur_l->v())) {
      auto _value = list<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<
                      LoopifyPairs::list<std::pair<uint64_t, uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[p, xs] =
          std::get<LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Cons>(
              cur_l->v());
      const auto &[a, b] = p;
      auto _cell = LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Cons(
          std::make_pair(b, a), nullptr);
      LoopifyPairs::list<std::pair<uint64_t, uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<
                         LoopifyPairs::list<std::pair<uint64_t, uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<LoopifyPairs::list<std::pair<uint64_t, uint64_t>>::Cons>(
              _node.v_mut())
              .l;
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}
