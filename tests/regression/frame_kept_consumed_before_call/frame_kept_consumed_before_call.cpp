#include "frame_kept_consumed_before_call.h"

List<uint64_t> FrameKeptConsumedBeforeCall::snoc(List<uint64_t> x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<List<uint64_t>> _head{};
  crane::rc<List<uint64_t>> *_write = &_head;
  crane::rc<List<uint64_t>> _own = crane::rc<List<uint64_t>>();
  bool _uniq = true;
  const List<uint64_t> *cur_x = &x;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_x->v())) {
      *_write = crane::make_rc<List<uint64_t>>(
          List<uint64_t>::cons(UINT64_C(0), List<uint64_t>::nil()));
      break;
    } else {
      const auto &[h, t] = std::get<List<uint64_t>::Cons>(cur_x->v());
      auto _rs = crane::reuse_step(_own, _uniq, t);
      *_write = crane::make_rc_reusing_unchecked(
          std::move(_rs.token), List<uint64_t>::Cons(h, nullptr));
      _write = &std::get<List<uint64_t>::Cons>((*_write)->v_mut()).l;
      _own = std::move(_rs.next);
      cur_x = _own.get();
      continue;
    }
  }
  return std::move(*_head);
}

List<List<uint64_t>>
FrameKeptConsumedBeforeCall::pairs(uint64_t fuel, List<List<uint64_t>> l) {
  // Explicit stack for the non-tail recursion of pairs.
  struct _call {
    List<List<uint64_t>> l;
    uint64_t fuel;
  };

  struct _after_pairs {
    List<uint64_t> y;
    List<uint64_t> x;
  };

  using _frame = std::variant<_call, _after_pairs>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(l), fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = std::move(l);
      } else {
        uint64_t k = fuel - 1;
        if (std::holds_alternative<List<List<uint64_t>>::Nil>(l.v_mut())) {
          _result = List<List<uint64_t>>::nil();
        } else {
          auto &[x, l0] = std::get<List<List<uint64_t>>::Cons>(l.v_mut());
          auto &&_sv0 = *l0;
          if (std::holds_alternative<List<List<uint64_t>>::Nil>(_sv0.v())) {
            _result = List<List<uint64_t>>::cons(std::move(x),
                                                 List<List<uint64_t>>::nil());
          } else {
            const auto &[z, rest] =
                std::get<List<List<uint64_t>>::Cons>(_sv0.v());
            List<uint64_t> y = snoc(x);
            _stack.emplace_back(_after_pairs{std::move(y), std::move(x)});
            _stack.emplace_back(
                _call{List<List<uint64_t>>::cons(z, crane::child(rest)), k});
          }
        }
      }
    } else {
      auto [y, x] = std::move(std::get<_after_pairs>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> r = std::move(_result);
      _result = List<List<uint64_t>>::cons(
          std::move(x), List<List<uint64_t>>::cons(std::move(y), std::move(r)));
    }
  }
  return _result;
}

List<List<uint64_t>>
FrameKeptConsumedBeforeCall::again(uint64_t fuel, List<List<uint64_t>> l) {
  // Explicit stack for the non-tail recursion of again.
  struct _call {
    List<List<uint64_t>> l;
    uint64_t fuel;
  };

  struct _after_again {
    List<uint64_t> x;
    List<uint64_t> y;
  };

  using _frame = std::variant<_call, _after_again>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(l), fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = std::move(l);
      } else {
        uint64_t k = fuel - 1;
        if (std::holds_alternative<List<List<uint64_t>>::Nil>(l.v_mut())) {
          _result = List<List<uint64_t>>::nil();
        } else {
          auto &[x, l0] = std::get<List<List<uint64_t>>::Cons>(l.v_mut());
          auto &&_sv0 = *l0;
          if (std::holds_alternative<List<List<uint64_t>>::Nil>(_sv0.v())) {
            _result = List<List<uint64_t>>::cons(std::move(x),
                                                 List<List<uint64_t>>::nil());
          } else {
            const auto &[_, rest] =
                std::get<List<List<uint64_t>>::Cons>(_sv0.v());
            _stack.emplace_back(_after_again{x, snoc(x)});
            _stack.emplace_back(_call{
                List<List<uint64_t>>::cons(std::move(x), crane::child(rest)),
                k});
          }
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_again>(_popped));
      _stack.pop_back();
      List<List<uint64_t>> r = std::move(_result);
      _result = List<List<uint64_t>>::cons(
          std::move(y), List<List<uint64_t>>::cons(std::move(x), std::move(r)));
    }
  }
  return _result;
}
