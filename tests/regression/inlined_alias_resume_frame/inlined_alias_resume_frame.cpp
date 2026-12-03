#include "inlined_alias_resume_frame.h"

uint64_t InlinedAliasResumeFrame::h(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_first_h {
    uint64_t n;
    uint64_t m;
  };

  struct _after_second_h {
    uint64_t n;
    uint64_t h_m;
  };

  using _frame = std::variant<_call, _after_first_h, _after_second_h>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 1;
      } else {
        uint64_t m = n - 1;
        _stack.emplace_back(_after_first_h{n, m});
        _stack.emplace_back(_call{m});
      }
    } else if (std::holds_alternative<_after_first_h>(_popped)) {
      auto [n, m] = std::move(std::get<_after_first_h>(_popped));
      _stack.pop_back();
      uint64_t r1 = _result;
      _stack.emplace_back(_after_second_h{n, r1});
      _stack.emplace_back(_call{m});
    } else {
      auto [n, r1] = std::move(std::get<_after_second_h>(_popped));
      _stack.pop_back();
      _result = r1 + _result + n + List<uint64_t>::nil().length() +
                List<bool>::nil().length();
    }
  }
  return _result;
}
