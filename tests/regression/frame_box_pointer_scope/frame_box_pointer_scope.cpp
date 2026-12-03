#include "frame_box_pointer_scope.h"

uint64_t FrameBoxPointerScope::z4(const List<Sum<bool, uint64_t>> &l,
                                  const List<std::pair<uint64_t, bool>> &m) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<std::pair<uint64_t, bool>> m;
    List<Sum<bool, uint64_t>> l;
  };

  struct _call_go {
    uint64_t _x1;
    List<uint64_t> k;
    crane::shared_box<List<Sum<bool, uint64_t>>> r;
    crane::shared_box<List<std::pair<uint64_t, bool>>> s;
  };

  using _frame = std::variant<_call, _call_go>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{m, l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [m, l] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      if (crane::holds_alternative<List<Sum<bool, uint64_t>>::Nil>(l.v())) {
        _result = 5;
      } else {
        const auto &[_, r] = crane::get<List<Sum<bool, uint64_t>>::Cons>(l.v());
        if (crane::holds_alternative<List<std::pair<uint64_t, bool>>::Nil>(
                m.v())) {
          _result = 6;
        } else {
          const auto &[_, s] =
              crane::get<List<std::pair<uint64_t, bool>>::Cons>(m.v());
          _stack.emplace_back(
              _call_go{UINT64_C(0), List<uint64_t>::nil(), r, s});
        }
      }
    } else {
      auto [_x1, k, r, s] = std::move(crane::get<_call_go>(_popped));
      _stack.pop_back();
      if (crane::holds_alternative<List<uint64_t>::Nil>(k.v())) {
        _stack.emplace_back(_call{*s, *r});
      } else {
        const auto &[_, rest] = crane::get<List<uint64_t>::Cons>(k.v());
        _stack.emplace_back(
            _call_go{UINT64_C(0), *rest, std::move(r), std::move(s)});
      }
    }
  }
  return _result;
}
