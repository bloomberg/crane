#include "loopify_pair_option_child.h"

uint64_t LoopifyPairOptionChild::sum(const LoopifyPairOptionChild::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyPairOptionChild::tree t;
  };

  struct _after_first_sum {
    uint64_t x;
    std::optional<LoopifyPairOptionChild::tree> o;
  };

  struct _after_second_sum {
    uint64_t x;
    uint64_t sum_l;
  };

  using _frame = std::variant<_call, _after_first_sum, _after_second_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPairOptionChild::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, p] =
            std::get<LoopifyPairOptionChild::tree::Node>(t.v());
        const auto &[x, o] = *p;
        _stack.emplace_back(_after_first_sum{x, o});
        _stack.emplace_back(_call{*l});
      }
    } else if (std::holds_alternative<_after_first_sum>(_popped)) {
      auto [x, o] = std::move(std::get<_after_first_sum>(_popped));
      _stack.pop_back();
      uint64_t _tmp2 = _result;
      uint64_t _tmp1;
      if (o.has_value()) {
        const LoopifyPairOptionChild::tree &u = *o;
        _stack.emplace_back(_after_second_sum{x, _tmp2});
        _stack.emplace_back(_call{u});
      } else {
        _tmp1 = 0;
        _result = _tmp2 + x + _tmp1;
      }
    } else {
      auto [x, sum_l] = std::move(std::get<_after_second_sum>(_popped));
      _stack.pop_back();
      _result = sum_l + x + _result;
    }
  }
  return _result;
}
