#include "perceus_reuse_loopify.h"

R::lst R::rev_append1(const R::lst &l, R::lst acc) {
  R::lst cur_acc = std::move(acc);
  const R::lst *cur_l = &l;
  while (const auto *c = std::get_if<R::lst::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    cur_acc = lst::cons(x, std::move(cur_acc));
    cur_l = xs.get();
  }
  return cur_acc;
}

R::lst R::rev1(const R::lst &l) { return rev_append1(l, lst::nil()); }

uint64_t R::sum1(const R::lst &l) {
  // _stack holds the calls still to run and the work left after each.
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
      const R::lst &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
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
