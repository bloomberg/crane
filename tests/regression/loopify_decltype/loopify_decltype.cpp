#include "loopify_decltype.h"

uint64_t LoopifyDecltype::count_true(const List<bool> &xs) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<bool> *xs;
  };

  struct _after_count_true {
    bool b;
  };

  using _frame = std::variant<_call, _after_count_true>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&xs});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<bool> &xs = *std::get<_call>(_popped).xs;
      _stack.pop_back();
      if (std::holds_alternative<List<bool>::Nil>(xs.v())) {
        _result = 0;
      } else {
        const auto &[b, rest] = std::get<List<bool>::Cons>(xs.v());
        _stack.emplace_back(_after_count_true{b});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [b] = std::move(std::get<_after_count_true>(_popped));
      _stack.pop_back();
      _result = (b ? UINT64_C(1) : UINT64_C(0)) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyDecltype::sum_flagged(const List<LoopifyDecltype::item> &xs) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyDecltype::item> *xs;
  };

  struct _after_sum_flagged {
    LoopifyDecltype::item x;
  };

  using _frame = std::variant<_call, _after_sum_flagged>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&xs});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyDecltype::item> &xs = *std::get<_call>(_popped).xs;
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyDecltype::item>::Nil>(xs.v())) {
        _result = 0;
      } else {
        const auto &[x, rest] =
            std::get<List<LoopifyDecltype::item>::Cons>(xs.v());
        _stack.emplace_back(_after_sum_flagged{x});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_flagged>(_popped));
      _stack.pop_back();
      _result = (x.item_flag ? x.item_val : 0) + _result;
    }
  }
  return _result;
}
