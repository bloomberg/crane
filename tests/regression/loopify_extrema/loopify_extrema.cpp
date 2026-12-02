#include "loopify_extrema.h"

uint64_t LoopifyExtrema::maximum(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of maximum.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_maximum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_maximum>;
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
          _stack.emplace_back(_after_maximum{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_maximum>(_popped));
      _stack.pop_back();
      uint64_t max_rest = _result;
      if (max_rest < x) {
        _result = x;
      } else {
        _result = max_rest;
      }
    }
  }
  return _result;
}

uint64_t LoopifyExtrema::minimum(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of minimum.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_minimum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_minimum>;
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
          _stack.emplace_back(_after_minimum{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_minimum>(_popped));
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

std::pair<uint64_t, uint64_t> LoopifyExtrema::minmax(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of minmax.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_minmax {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_minmax>;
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
        auto &&_sv = *xs;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
          _result = std::make_pair(x, x);
        } else {
          _stack.emplace_back(_after_minmax{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_minmax>(_popped));
      _stack.pop_back();
      auto [lo, hi] = std::move(_result);
      _result = std::make_pair(std::min(x, lo), std::max(x, hi));
    }
  }
  return _result;
}

uint64_t LoopifyExtrema::lex_compare(const List<uint64_t> &l1,
                                     const List<uint64_t> &l2) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
        return 0;
      } else {
        return 1;
      }
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
        return 2;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
        if (x < y) {
          return 1;
        }
        if (y < x) {
          return 2;
        }
        cur_l2 = ys.get();
        cur_l1 = xs.get();
      }
    }
  }
}

bool LoopifyExtrema::all_equal(const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return true;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        return true;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x == y) {
          cur_l = xs.get();
        } else {
          return false;
        }
      }
    }
  }
}

bool LoopifyExtrema::is_sorted(const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return true;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        return true;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x <= y) {
          cur_l = xs.get();
        } else {
          return false;
        }
      }
    }
  }
}
