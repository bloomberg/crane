#include "lent_alias_by_reference.h"

uint64_t LentAliasByReference::bag_size(const LentAliasByReference::bag &x) {
  return x.length();
}

uint64_t
LentAliasByReference::big_bag_size(const LentAliasByReference::big_bag &x) {
  return x.length();
}

uint64_t LentAliasByReference::bag_sum(const List<uint64_t> &b) {
  // Explicit stack for the non-tail recursion of bag_sum.
  struct _call {
    const List<uint64_t> *b;
  };

  struct _after_bag_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_bag_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&b});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [b_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &b = *b_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(b.v())) {
        _result = 0;
      } else {
        const auto &[x, r] = std::get<List<uint64_t>::Cons>(b.v());
        _stack.emplace_back(_after_bag_sum{x});
        _stack.emplace_back(_call{r.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_bag_sum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t LentAliasByReference::dot(const List<uint64_t> &a,
                                   const List<uint64_t> &b) {
  // Explicit stack for the non-tail recursion of dot.
  struct _call {
    const List<uint64_t> *b;
    const List<uint64_t> *a;
  };

  struct _after_dot {
    uint64_t x;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_dot>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&b, &a});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [b_ptr, a_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &b = *b_ptr;
      const List<uint64_t> &a = *a_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(a.v())) {
        _result = 0;
      } else {
        const auto &[x, a_] = std::get<List<uint64_t>::Cons>(a.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(b.v())) {
          _result = 0;
        } else {
          const auto &[y, b_] = std::get<List<uint64_t>::Cons>(b.v());
          _stack.emplace_back(_after_dot{x, y});
          _stack.emplace_back(_call{b_.get(), a_.get()});
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_dot>(_popped));
      _stack.pop_back();
      _result = x * y + _result;
    }
  }
  return _result;
}

LentAliasByReference::bag LentAliasByReference::push(uint64_t x,
                                                     const List<uint64_t> &b) {
  return List<uint64_t>::cons(x, b);
}
