#include "perceus_reuse_loopify.h"

R::lst R::rev_append1(const R::lst &l, R::lst acc) {
  // Tail recursion as a loop.
  R::lst cur_acc = std::move(acc);
  const R::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<R::lst::Nil>(cur_l->v())) {
      return cur_acc;
    } else {
      const auto &[x, xs] = std::get<R::lst::Cons>(cur_l->v());
      cur_acc = lst::cons(x, std::move(cur_acc));
      cur_l = xs.get();
    }
  }
}

R::lst R::rev1(const R::lst &l) { return rev_append1(l, lst::nil()); }

uint64_t R::sum1(const R::lst &l) {
  // Explicit stack for the non-tail recursion of sum1.
  struct _call {
    const R::lst *l;
  };

  struct _after_sum1 {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum1>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const R::lst &l = *l_ptr;
      if (std::holds_alternative<R::lst::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<R::lst::Cons>(l.v());
        _stack.emplace_back(_after_sum1{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum1>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}
