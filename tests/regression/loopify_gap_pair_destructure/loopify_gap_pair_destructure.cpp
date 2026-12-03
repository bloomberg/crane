#include "loopify_gap_pair_destructure.h"

std::pair<uint64_t, uint64_t> LoopifyGapPairDestructure::swap_pair(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_swap_pair {};

  using _frame = std::variant<_call, _after_swap_pair>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        uint64_t m = n - 1;
        _stack.emplace_back(_after_swap_pair{});
        _stack.emplace_back(_call{m});
      }
    } else {
      _stack.pop_back();
      auto [a, b] = std::move(_result);
      _result = std::make_pair(b, a + 1);
    }
  }
  return _result;
}
