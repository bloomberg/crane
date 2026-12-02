#include "loopify_frame_ptr_escape.h"

uint64_t LoopifyFramePtrEscape::hd(const LoopifyFramePtrEscape::lst &l) {
  if (std::holds_alternative<LoopifyFramePtrEscape::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<LoopifyFramePtrEscape::lst::Cons>(l.v());
    return x;
  }
}

uint64_t LoopifyFramePtrEscape::walk(uint64_t n,
                                     const LoopifyFramePtrEscape::lst &l,
                                     const LoopifyFramePtrEscape::lst &acc) {
  // Explicit stack for the non-tail recursion of walk.
  struct _call {
    LoopifyFramePtrEscape::lst acc;
    LoopifyFramePtrEscape::lst l;
    uint64_t n;
  };

  struct _after_walk {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_walk>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{acc, l, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [acc, l, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = hd(acc);
      } else {
        uint64_t m = n - 1;
        if (std::holds_alternative<LoopifyFramePtrEscape::lst::Nil>(l.v_mut())) {
          _result = 0;
        } else {
          auto &[x, t] = std::get<LoopifyFramePtrEscape::lst::Cons>(l.v_mut());
          _stack.emplace_back(_after_walk{x});
          _stack.emplace_back(
              _call{*t, lst::cons(m + 1, lst::cons(m, lst::nil())), m});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_walk>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyFramePtrEscape::go(uint64_t n) {
  return walk(n, lst::cons(UINT64_C(5), lst::cons(UINT64_C(7), lst::nil())),
              lst::nil());
}
