#include "loopify_numeric_misc.h"

uint64_t LoopifyNumericMisc::sum_abs(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_abs.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_sum_abs {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_abs>;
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
        _stack.emplace_back(_after_sum_abs{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_abs>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericMisc::alternating_ops(uint64_t n) {
  // Explicit stack for the non-tail recursion of alternating_ops.
  struct _call {
    uint64_t n;
  };

  struct _after_alternating_ops {
    uint64_t n_;
  };

  struct _after_alternating_ops_in_false {
    uint64_t n_;
  };

  using _frame = std::variant<_call, _after_alternating_ops,
                              _after_alternating_ops_in_false>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 0;
      } else {
        uint64_t n_ = n - 1;
        if ((n_ + 1) % UINT64_C(2) == UINT64_C(0)) {
          _stack.emplace_back(_after_alternating_ops{n_});
        } else {
          _stack.emplace_back(_after_alternating_ops_in_false{n_});
        }
        _stack.emplace_back(_call{n_});
      }
    } else if (std::holds_alternative<_after_alternating_ops>(_popped)) {
      auto [n_] = std::move(std::get<_after_alternating_ops>(_popped));
      _stack.pop_back();
      _result = n_ + 1 + _result;
    } else {
      auto [n_] = std::move(std::get<_after_alternating_ops_in_false>(_popped));
      _stack.pop_back();
      _result = (n_ + 1) * UINT64_C(2) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericMisc::count_even(const List<uint64_t> &l) {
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
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x % 2 == 0) {
        ++_pending;
      }
      cur_l = xs.get();
    }
  }
}

uint64_t LoopifyNumericMisc::count_odd(const List<uint64_t> &l) {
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
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x % 2 == 1) {
        ++_pending;
      }
      cur_l = xs.get();
    }
  }
}

uint64_t LoopifyNumericMisc::product(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of product.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_product {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_product>;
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
        _result = 1;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_product{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_product>(_popped));
      _stack.pop_back();
      _result = x * _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericMisc::sum_of_squares(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_of_squares.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_sum_of_squares {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_of_squares>;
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
        _stack.emplace_back(_after_sum_of_squares{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_of_squares>(_popped));
      _stack.pop_back();
      _result = x * x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyNumericMisc::max_two(uint64_t a, uint64_t b) {
  if (a < b) {
    return b;
  }
  return a;
}

uint64_t LoopifyNumericMisc::list_max(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of list_max.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_list_max {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_list_max>;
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
          _stack.emplace_back(_after_list_max{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_list_max>(_popped));
      _stack.pop_back();
      _result = max_two(x, _result);
    }
  }
  return _result;
}

uint64_t LoopifyNumericMisc::list_min(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of list_min.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_list_min {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_list_min>;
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
          _stack.emplace_back(_after_list_min{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_list_min>(_popped));
      _stack.pop_back();
      uint64_t min_rest = _result;
      if (x < min_rest) {
        _result = x;
      } else {
        _result = min_rest;
      }
    }
  }
  return _result;
}
