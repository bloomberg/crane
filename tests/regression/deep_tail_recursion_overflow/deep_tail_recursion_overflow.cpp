#include "deep_tail_recursion_overflow.h"

DeepTailRecursionOverflow::chain
DeepTailRecursionOverflow::build(uint64_t n,
                                 DeepTailRecursionOverflow::chain acc) {
  // Tail recursion as a loop.
  DeepTailRecursionOverflow::chain cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t k = n - 1;
    cur_acc = chain::link(std::move(cur_acc), n);
    n = k;
  }
  return cur_acc;
}

uint64_t
DeepTailRecursionOverflow::total_of(const DeepTailRecursionOverflow::chain &c) {
  // Explicit stack for the non-tail recursion of total_of.
  struct _call {
    const DeepTailRecursionOverflow::chain *c;
  };

  struct _after_total_of {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_total_of>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&c});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [c_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const DeepTailRecursionOverflow::chain &c = *c_ptr;
      if (std::holds_alternative<DeepTailRecursionOverflow::chain::End_>(c.v())) {
        const auto &[n] =
            std::get<DeepTailRecursionOverflow::chain::End_>(c.v());
        _result = std::move(n);
      } else {
        const auto &[c_, n] =
            std::get<DeepTailRecursionOverflow::chain::Link>(c.v());
        _stack.emplace_back(_after_total_of{n});
        _stack.emplace_back(_call{c_.get()});
      }
    } else {
      auto [n] = std::move(std::get<_after_total_of>(_popped));
      _stack.pop_back();
      _result = n + _result;
    }
  }
  return _result;
}
