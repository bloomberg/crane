#include "loopify_reuse_bool_qualified.h"

LoopifyReuseBoolQualified::lst
LoopifyReuseBoolQualified::build(uint64_t n,
                                 LoopifyReuseBoolQualified::lst acc) {
  // Tail recursion as a loop.
  LoopifyReuseBoolQualified::lst cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t m = n - 1;
    cur_acc = lst::cons(n, std::move(cur_acc));
    n = m;
  }
  return cur_acc;
}

uint64_t
LoopifyReuseBoolQualified::sum(const LoopifyReuseBoolQualified::lst &l) {
  // Explicit stack for the non-tail recursion of sum.
  struct _call {
    const LoopifyReuseBoolQualified::lst *l;
  };

  struct _after_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyReuseBoolQualified::lst &l = *l_ptr;
      if (std::holds_alternative<LoopifyReuseBoolQualified::lst::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, t] =
            std::get<LoopifyReuseBoolQualified::lst::Cons>(l.v());
        _stack.emplace_back(_after_sum{x});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

LoopifyReuseBoolQualified::lst
LoopifyReuseBoolQualified::incr(LoopifyReuseBoolQualified::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseBoolQualified::lst> _head{};
  crane::rc<LoopifyReuseBoolQualified::lst> *_write = &_head;
  crane::rc<LoopifyReuseBoolQualified::lst> _own =
      crane::rc<LoopifyReuseBoolQualified::lst>();
  bool _uniq = true;
  const LoopifyReuseBoolQualified::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyReuseBoolQualified::lst::Nil>(cur_l->v())) {
      *_write = crane::make_rc<LoopifyReuseBoolQualified::lst>(lst::nil());
      break;
    } else {
      const auto &[x, t] =
          std::get<LoopifyReuseBoolQualified::lst::Cons>(cur_l->v());
      auto _rs = crane::reuse_step(_own, _uniq, t);
      *_write = crane::make_rc_reusing_unchecked(
          std::move(_rs.token),
          LoopifyReuseBoolQualified::lst::Cons(x + 1, nullptr));
      _write =
          &std::get<LoopifyReuseBoolQualified::lst::Cons>((*_write)->v_mut()).a1;
      _own = std::move(_rs.next);
      cur_l = _own.get();
      continue;
    }
  }
  return std::move(*_head);
}

uint64_t LoopifyReuseBoolQualified::go(uint64_t n) {
  return sum(incr(build(n, lst::nil())));
}
