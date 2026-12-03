#include "loopify_block_template_frame.h"

List<uint64_t> LoopifyBlockTemplateFrame::doubles(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_doubles {
    uint64_t d;
  };

  using _frame = std::variant<_call, _after_doubles>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t m = n - 1;
        uint64_t d;
        d = n * 2;
        _stack.emplace_back(_after_doubles{d});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [d] = std::move(std::get<_after_doubles>(_popped));
      _stack.pop_back();
      List<uint64_t> rest = std::move(_result);
      _result = List<uint64_t>::cons(d, std::move(rest));
    }
  }
  return _result;
}
