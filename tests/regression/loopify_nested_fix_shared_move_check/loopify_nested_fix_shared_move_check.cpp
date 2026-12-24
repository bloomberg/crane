#include "loopify_nested_fix_shared_move_check.h"

uint64_t LoopifyNestedFixSharedMoveCheck::g(const List<uint64_t> &l,
                                            const List<uint64_t> &a) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k =
      crane::immortal(List<bool>::cons(true, List<bool>::nil()));

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<uint64_t> l;
  };

  struct _call_go {
    uint64_t _x0;
    List<bool> m;
    List<uint64_t> a;
    List<uint64_t> l;
    crane::shared_box<List<uint64_t>> r;
  };

  struct _after_g {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _call_go, _after_g>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [l] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      if (crane::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = a.length();
      } else {
        const auto &[_, r] = crane::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_call_go{UINT64_C(6), k, a, std::move(l), r});
      }
    } else if (crane::holds_alternative<_call_go>(_popped)) {
      auto [_x0, m, a, l, r] = std::move(crane::get<_call_go>(_popped));
      _stack.pop_back();
      if (crane::holds_alternative<List<bool>::Nil>(m.v())) {
        _stack.emplace_back(_after_g{std::move(l)});
        _stack.emplace_back(_call{*r});
      } else {
        const auto &[_, q] = crane::get<List<bool>::Cons>(m.v());
        _stack.emplace_back(
            _call_go{UINT64_C(0), *q, a, std::move(l), std::move(r)});
      }
    } else {
      auto [l] = std::move(crane::get<_after_g>(_popped));
      _stack.pop_back();
      _result = l.length() + _result;
    }
  }
  return _result;
}
