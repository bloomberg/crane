#include "frame_save_closure_captured_ref.h"

uint64_t FrameSaveClosureCapturedRef::g(
    const std::shared_ptr<std::vector<std::pair<uint64_t, uint64_t>>> &q,
    uint64_t i) {
  uint64_t k = 3;

  // Explicit stack for the non-tail recursion of h5.
  struct _call {
    uint64_t k;
  };

  struct _after_h5 {
    std::shared_ptr<std::pair<uint64_t, uint64_t>> r;
  };

  using _frame = std::variant<_call, _after_h5>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [k] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (k == 0) {
        _result = 1;
      } else {
        uint64_t k_ = k - 1;
        std::shared_ptr<std::pair<uint64_t, uint64_t>> r =
            std::make_shared<std::pair<uint64_t, uint64_t>>(
                std::make_pair(i, UINT64_C(0)));
        auto h11 = [&](uint64_t j) -> uint64_t {
          // Tail recursion as a loop.
          while (j != 0) {
            uint64_t j_ = j - 1;
            auto [_, _] = (*q)[0];
            auto [_, v] = *r;
            *r = std::make_pair(v + v, v);
            j = j_;
          }
          return 0;
        };
        uint64_t _x0 = h11(UINT64_C(2));
        _stack.emplace_back(_after_h5{std::move(r)});
        _stack.emplace_back(_call{k_});
      }
    } else {
      auto [r] = std::move(std::get<_after_h5>(_popped));
      _stack.pop_back();
      *r = std::make_pair(_result, _result);
      ++_result;
    }
  }
  return _result;
}
