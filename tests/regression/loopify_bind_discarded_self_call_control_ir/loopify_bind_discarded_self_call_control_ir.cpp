#include "loopify_bind_discarded_self_call_control_ir.h"

uint64_t LoopifyBindDiscardedSelfCallControlIr::p(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  using _frame = std::variant<_call>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    auto [n] = std::move(std::get<_call>(_popped));
    _stack.pop_back();
    if (n == 0) {
      std::cout << "z";
      _result = 1;
    } else {
      uint64_t k = n - 1;
      p(k);
      _stack.emplace_back(_call{k});
    }
  }
  return _result;
}

uint64_t LoopifyBindDiscardedSelfCallControlIr::t() { return p(2); }
