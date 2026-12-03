#include "loop_helper_param_redeclared_by_frame.h"

uint64_t LoopHelperParamRedeclaredByFrame::g(uint64_t y) {
  auto h = [&](uint64_t k, uint64_t acc) -> uint64_t {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t acc;
      uint64_t k;
    };

    struct _after_h {
      uint64_t acc;
    };

    using _frame = std::variant<_call, _after_h>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{acc, k});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [acc, k] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (k == 0) {
          _result = y;
        } else {
          uint64_t k_ = k - 1;
          _stack.emplace_back(_after_h{acc});
          _stack.emplace_back(_call{UINT64_C(3), k_});
        }
      } else {
        auto [acc] = std::move(std::get<_after_h>(_popped));
        _stack.pop_back();
        _result = _result + acc;
      }
    }
    return _result;
  };
  uint64_t a = h(UINT64_C(5), y);
  uint64_t b = h(UINT64_C(2), y);
  return a + b;
}
