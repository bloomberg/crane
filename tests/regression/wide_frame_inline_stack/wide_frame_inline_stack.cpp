#include "wide_frame_inline_stack.h"

WideFrameInlineStack::state
WideFrameInlineStack::join(const WideFrameInlineStack::state &s,
                           const WideFrameInlineStack::state &r) {
  return state{s.n + r.n, s.big};
}

WideFrameInlineStack::state
WideFrameInlineStack::run(uint64_t depth, WideFrameInlineStack::state s) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    WideFrameInlineStack::state s;
    uint64_t depth;
  };

  struct _after_run {
    WideFrameInlineStack::state s;
  };

  using _frame = std::variant<_call, _after_run>;
  WideFrameInlineStack::state _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(s), depth});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [s, depth] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (depth == 0) {
        _result = std::move(s);
      } else {
        uint64_t d = depth - 1;
        _stack.emplace_back(_after_run{s});
        _stack.emplace_back(_call{state{s.n, s.big}, d});
      }
    } else {
      auto [s] = std::move(std::get<_after_run>(_popped));
      _stack.pop_back();
      _result = join(s, _result);
    }
  }
  return _result;
}

uint64_t WideFrameInlineStack::t(uint64_t depth) {
  return run(depth, state{1, z5}).n;
}
