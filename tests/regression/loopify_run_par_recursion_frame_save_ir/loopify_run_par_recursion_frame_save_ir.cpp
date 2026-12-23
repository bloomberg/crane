#include "loopify_run_par_recursion_frame_save_ir.h"

uint64_t LoopifyRunParRecursionFrameSaveIr::sum(uint64_t d, uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t d;
  };

  struct _after_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{d});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [d] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (d == 0) {
        _result = n;
      } else {
        uint64_t k = d - 1;
        auto f1 = [=](uint64_t _x0) -> uint64_t { return sum(k, _x0); };
        uint64_t add1 = n + 1;
        std::shared_future<uint64_t> f =
            std::async(std::launch::async, std::move(f1), add1).share();
        uint64_t x = f.get();
        _stack.emplace_back(_after_sum{x});
        _stack.emplace_back(_call{k});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}
