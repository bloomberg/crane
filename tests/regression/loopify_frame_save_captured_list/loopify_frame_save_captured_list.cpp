#include "loopify_frame_save_captured_list.h"

uint64_t LoopifyFrameSaveCapturedList::outer_sum(uint64_t k) {
  uint64_t acc = 0;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t acc;
    uint64_t n;
  };

  struct _after_outer {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _after_outer>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{acc, k});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [acc, k] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (k == 0) {
        _result = acc;
      } else {
        uint64_t m = k - 1;
        List<uint64_t> l = List<uint64_t>::cons(m, List<uint64_t>::nil());
        auto inner = [&](uint64_t i, uint64_t a) -> uint64_t {
          while (i != 0) {
            a = a + l.length();
            --i;
          }
          return a + m;
        };
        uint64_t y = inner(UINT64_C(2), acc);
        _stack.emplace_back(_after_outer{std::move(l)});
        _stack.emplace_back(_call{y, m});
      }
    } else {
      auto [l] = std::move(std::get<_after_outer>(_popped));
      _stack.pop_back();
      _result = _result + l.length();
    }
  }
  return _result;
}
