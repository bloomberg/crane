#include "loopify_extrema.h"

uint64_t LoopifyExtrema::maximum(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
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
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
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
  // _stack holds the calls still to run and the work left after each.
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
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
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
  // _stack holds the calls still to run and the work left after each.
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
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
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
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l1->v())) {
    const auto &[x, xs] = *c;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
      return 2;
    }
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
  if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
    return 0;
  }
  return 1;
}

bool LoopifyExtrema::all_equal(const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
      return true;
    }
    const auto &[y, _] = std::get<List<uint64_t>::Cons>(xs->v());
    if (x == y) {
      cur_l = xs.get();
    } else {
      return false;
    }
  }
  return true;
}

bool LoopifyExtrema::is_sorted(const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
      return true;
    }
    const auto &[y, _] = std::get<List<uint64_t>::Cons>(xs->v());
    if (x <= y) {
      cur_l = xs.get();
    } else {
      return false;
    }
  }
  return true;
}
