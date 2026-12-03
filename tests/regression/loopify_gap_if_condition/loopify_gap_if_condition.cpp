#include "loopify_gap_if_condition.h"

uint64_t LoopifyGapIfCondition::parity(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_parity {};

  using _frame = std::variant<_call, _after_parity>;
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
        uint64_t m = n - 1;
        _stack.emplace_back(_after_parity{});
        _stack.emplace_back(_call{m});
      }
    } else {
      _stack.pop_back();
      if (_result == 0) {
        _result = 1;
      } else {
        _result = 0;
      }
    }
  }
  return _result;
}
