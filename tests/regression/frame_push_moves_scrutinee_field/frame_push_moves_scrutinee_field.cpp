#include "frame_push_moves_scrutinee_field.h"

uint64_t FramePushMovesScrutineeField::weigh(const List<List<uint64_t>> &s,
                                             const List<uint64_t> &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<uint64_t> x;
    const List<List<uint64_t>> *s;
  };

  struct _call_weigh1 {
    List<uint64_t> t;
    List<List<uint64_t>> s;
  };

  struct _after_first_weigh1 {
    List<uint64_t> t;
    List<uint64_t> x0;
    const List<List<uint64_t>> *xs;
  };

  struct _after_second_weigh {
    List<uint64_t> x0;
    uint64_t weigh1_result;
  };

  using _frame = std::variant<_call, _call_weigh1, _after_first_weigh1,
                              _after_second_weigh>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{x, &s});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<List<uint64_t>> &s = *std::get<_call>(_popped).s;
      auto [x, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_weigh1{std::move(x), s});
    } else if (std::holds_alternative<_call_weigh1>(_popped)) {
      auto [t, s] = std::move(std::get<_call_weigh1>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(s.v())) {
        _result = 0;
      } else {
        const auto &[x0, xs] = std::get<List<List<uint64_t>>::Cons>(s.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(t.v())) {
          _result = 0;
        } else {
          const auto &[_, ys] = std::get<List<uint64_t>::Cons>(t.v());
          _stack.emplace_back(_after_first_weigh1{t, x0, xs.get()});
          _stack.emplace_back(_call_weigh1{*ys, std::move(s)});
        }
      }
    } else if (std::holds_alternative<_after_first_weigh1>(_popped)) {
      const List<List<uint64_t>> &xs =
          *std::get<_after_first_weigh1>(_popped).xs;
      auto [t, x0, _] = std::move(std::get<_after_first_weigh1>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_weigh{std::move(x0), _result});
      _stack.emplace_back(_call{std::move(t), &xs});
    } else {
      auto [x0, weigh1_result] =
          std::move(std::get<_after_second_weigh>(_popped));
      _stack.pop_back();
      _result = weigh1_result + x0.length() + _result;
    }
  }
  return _result;
}
