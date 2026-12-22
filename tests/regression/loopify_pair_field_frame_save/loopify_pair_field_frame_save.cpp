#include "loopify_pair_field_frame_save.h"

uint64_t
LoopifyPairFieldFrameSave::size(const LoopifyPairFieldFrameSave::p &t0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyPairFieldFrameSave::p t0;
  };

  struct _after_first_size {
    std::shared_ptr<LoopifyPairFieldFrameSave::p> r;
    std::shared_ptr<LoopifyPairFieldFrameSave::p> s;
    LoopifyPairFieldFrameSave::p b;
  };

  struct _after_second_size {
    std::shared_ptr<LoopifyPairFieldFrameSave::p> r;
    std::shared_ptr<LoopifyPairFieldFrameSave::p> s;
    uint64_t size_a;
  };

  struct _after_third_size {
    std::shared_ptr<LoopifyPairFieldFrameSave::p> s;
    uint64_t _tmp5;
  };

  struct _after_fourth_size {
    uint64_t _tmp5;
    uint64_t size_r;
  };

  using _frame = std::variant<_call, _after_first_size, _after_second_size,
                              _after_third_size, _after_fourth_size>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t0});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t0] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPairFieldFrameSave::p::L>(t0.v())) {
        _result = 1;
      } else {
        const auto &[q, r, s] =
            std::get<LoopifyPairFieldFrameSave::p::N>(t0.v());
        const auto &[a, b] = *q;
        _stack.emplace_back(_after_first_size{r, s, b});
        _stack.emplace_back(_call{a});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      auto [r, s, b] = std::move(std::get<_after_first_size>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_size{std::move(r), std::move(s), _result});
      _stack.emplace_back(_call{std::move(b)});
    } else if (std::holds_alternative<_after_second_size>(_popped)) {
      auto [r, s, size_a] = std::move(std::get<_after_second_size>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_third_size{std::move(s), size_a + _result});
      _stack.emplace_back(_call{*r});
    } else if (std::holds_alternative<_after_third_size>(_popped)) {
      auto [s, _tmp5_saved] = std::move(std::get<_after_third_size>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_fourth_size{_tmp5_saved, _result});
      _stack.emplace_back(_call{*s});
    } else {
      auto [_tmp5_saved, size_r] =
          std::move(std::get<_after_fourth_size>(_popped));
      _stack.pop_back();
      _result = _tmp5_saved + size_r + _result;
    }
  }
  return _result;
}
