#include "loopify_gap_ackermann.h"

uint64_t LoopifyGapAckermann::ack(uint64_t m, uint64_t x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t x;
    uint64_t m;
  };

  struct _call_ack_n {
    uint64_t n;
    uint64_t m;
  };

  struct _after_first_ack_n {
    uint64_t m_;
  };

  using _frame = std::variant<_call, _call_ack_n, _after_first_ack_n>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{x, m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x, m] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_ack_n{x, m});
    } else if (std::holds_alternative<_call_ack_n>(_popped)) {
      auto [n, m] = std::move(std::get<_call_ack_n>(_popped));
      _stack.pop_back();
      if (m == 0) {
        _result = n + 1;
      } else {
        uint64_t m_ = m - 1;
        if (n == 0) {
          _stack.emplace_back(_call{UINT64_C(1), m_});
        } else {
          uint64_t n_ = n - 1;
          _stack.emplace_back(_after_first_ack_n{m_});
          _stack.emplace_back(_call_ack_n{n_, m});
        }
      }
    } else {
      auto [m_] = std::move(std::get<_after_first_ack_n>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call{_result, m_});
    }
  }
  return _result;
}
