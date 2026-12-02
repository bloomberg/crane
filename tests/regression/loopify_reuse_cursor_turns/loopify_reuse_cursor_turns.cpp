#include "loopify_reuse_cursor_turns.h"

uint64_t LoopifyReuseCursorTurns::sum(const LoopifyReuseCursorTurns::lst &l) {
  // Explicit stack for the non-tail recursion of sum.
  struct _call {
    const LoopifyReuseCursorTurns::lst *l;
  };

  struct _after_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyReuseCursorTurns::lst &l = *l_ptr;
      if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyReuseCursorTurns::lst::Cons>(l.v());
        _stack.emplace_back(_after_sum{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

LoopifyReuseCursorTurns::lst
LoopifyReuseCursorTurns::keep_even(LoopifyReuseCursorTurns::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseCursorTurns::lst> _head{};
  crane::rc<LoopifyReuseCursorTurns::lst> *_write = &_head;
  crane::rc<LoopifyReuseCursorTurns::lst> _own =
      crane::rc<LoopifyReuseCursorTurns::lst>();
  bool _uniq = true;
  const LoopifyReuseCursorTurns::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(cur_l->v())) {
      *_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(lst::nil());
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyReuseCursorTurns::lst::Cons>(cur_l->v());
      if (Nat::even(x)) {
        auto _rs = crane::reuse_step(_own, _uniq, xs);
        *_write = crane::make_rc_reusing_unchecked(
            std::move(_rs.token),
            LoopifyReuseCursorTurns::lst::Cons(x, nullptr));
        _write =
            &std::get<LoopifyReuseCursorTurns::lst::Cons>((*_write)->v_mut()).a1;
        _own = std::move(_rs.next);
        cur_l = _own.get();
        continue;
      } else {
        auto _rs = crane::reuse_step(_own, _uniq, xs);
        _own = std::move(_rs.next);
        cur_l = _own.get();
        continue;
      }
    }
  }
  return std::move(*_head);
}

LoopifyReuseCursorTurns::lst
LoopifyReuseCursorTurns::skip_sums(uint64_t seen,
                                   LoopifyReuseCursorTurns::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseCursorTurns::lst> _head{};
  crane::rc<LoopifyReuseCursorTurns::lst> *_write = &_head;
  crane::rc<LoopifyReuseCursorTurns::lst> _own =
      crane::rc<LoopifyReuseCursorTurns::lst>();
  bool _uniq = true;
  const LoopifyReuseCursorTurns::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(cur_l->v())) {
      *_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(lst::nil());
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyReuseCursorTurns::lst::Cons>(cur_l->v());
      if (Nat::even(x)) {
        auto _rs = crane::reuse_step(_own, _uniq, xs);
        *_write = crane::make_rc_reusing_unchecked(
            std::move(_rs.token),
            LoopifyReuseCursorTurns::lst::Cons(x + seen, nullptr));
        _write =
            &std::get<LoopifyReuseCursorTurns::lst::Cons>((*_write)->v_mut()).a1;
        _own = std::move(_rs.next);
        cur_l = _own.get();
        continue;
      } else {
        auto _read = seen + sum(*xs);
        auto _rs = crane::reuse_step(_own, _uniq, xs);
        seen = _read;
        _own = std::move(_rs.next);
        cur_l = _own.get();
        continue;
      }
    }
  }
  return std::move(*_head);
}

LoopifyReuseCursorTurns::lst
LoopifyReuseCursorTurns::swap(LoopifyReuseCursorTurns::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyReuseCursorTurns::lst> _root{};
  crane::rc<LoopifyReuseCursorTurns::lst> *_write = nullptr;
  const LoopifyReuseCursorTurns::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(cur_l->v())) {
      auto _value = lst::nil();
      (_write ? *(*_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyReuseCursorTurns::lst::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(_sv0.v())) {
        auto _value = lst::cons(x, lst::nil());
        (_write ? *(*_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] =
            std::get<LoopifyReuseCursorTurns::lst::Cons>(_sv0.v());
        auto _cell = LoopifyReuseCursorTurns::lst::Cons(
            y, crane::make_rc<LoopifyReuseCursorTurns::lst>(
                   LoopifyReuseCursorTurns::lst::Cons(x, nullptr)));
        LoopifyReuseCursorTurns::lst &_node =
            _write ? *(*_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<LoopifyReuseCursorTurns::lst::Cons>(std::get<
                LoopifyReuseCursorTurns::lst::Cons>(_node.v_mut()).a1->v_mut())
                .a1;
        cur_l = ys.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

LoopifyReuseCursorTurns::lst
LoopifyReuseCursorTurns::stutter(LoopifyReuseCursorTurns::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseCursorTurns::lst> _head{};
  crane::rc<LoopifyReuseCursorTurns::lst> *_write = &_head;
  crane::rc<LoopifyReuseCursorTurns::lst> _own =
      crane::rc<LoopifyReuseCursorTurns::lst>();
  bool _uniq = true;
  const LoopifyReuseCursorTurns::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(cur_l->v())) {
      *_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(lst::nil());
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyReuseCursorTurns::lst::Cons>(cur_l->v());
      auto _read = x;
      auto _rs = crane::reuse_step(_own, _uniq, xs);
      auto _cell = crane::make_rc_reusing_unchecked(
          std::move(_rs.token),
          LoopifyReuseCursorTurns::lst::Cons(x + 1, nullptr));
      auto _cell1 = crane::make_rc<LoopifyReuseCursorTurns::lst>(
          LoopifyReuseCursorTurns::lst::Cons(std::move(_read), nullptr));
      std::get<LoopifyReuseCursorTurns::lst::Cons>(_cell->v_mut()).a1 =
          std::move(_cell1);
      *_write = std::move(_cell);
      _write =
          &std::get<LoopifyReuseCursorTurns::lst::Cons>(std::get<
              LoopifyReuseCursorTurns::lst::Cons>((*_write)->v_mut()).a1->v_mut())
              .a1;
      _own = std::move(_rs.next);
      cur_l = _own.get();
      continue;
    }
  }
  return std::move(*_head);
}

LoopifyReuseCursorTurns::lst
LoopifyReuseCursorTurns::scale(uint64_t acc, LoopifyReuseCursorTurns::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseCursorTurns::lst> _head{};
  crane::rc<LoopifyReuseCursorTurns::lst> *_write = &_head;
  crane::rc<LoopifyReuseCursorTurns::lst> _own =
      crane::rc<LoopifyReuseCursorTurns::lst>();
  bool _uniq = true;
  const LoopifyReuseCursorTurns::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(cur_l->v())) {
      *_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(lst::nil());
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyReuseCursorTurns::lst::Cons>(cur_l->v());
      auto _read = acc + x;
      auto _rs = crane::reuse_step(_own, _uniq, xs);
      *_write = crane::make_rc_reusing_unchecked(
          std::move(_rs.token),
          LoopifyReuseCursorTurns::lst::Cons(x * acc, nullptr));
      _write =
          &std::get<LoopifyReuseCursorTurns::lst::Cons>((*_write)->v_mut()).a1;
      acc = _read;
      _own = std::move(_rs.next);
      cur_l = _own.get();
      continue;
    }
  }
  return std::move(*_head);
}

LoopifyReuseCursorTurns::lst
LoopifyReuseCursorTurns::suffix_sums(LoopifyReuseCursorTurns::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseCursorTurns::lst> _head{};
  crane::rc<LoopifyReuseCursorTurns::lst> *_write = &_head;
  crane::rc<LoopifyReuseCursorTurns::lst> _own =
      crane::rc<LoopifyReuseCursorTurns::lst>();
  bool _uniq = true;
  const LoopifyReuseCursorTurns::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyReuseCursorTurns::lst::Nil>(cur_l->v())) {
      *_write = crane::make_rc<LoopifyReuseCursorTurns::lst>(lst::nil());
      break;
    } else {
      const auto &[_, xs] =
          std::get<LoopifyReuseCursorTurns::lst::Cons>(cur_l->v());
      auto _read = sum(*cur_l);
      auto _rs = crane::reuse_step(_own, _uniq, xs);
      *_write = crane::make_rc_reusing_unchecked(
          std::move(_rs.token),
          LoopifyReuseCursorTurns::lst::Cons(_read, nullptr));
      _write =
          &std::get<LoopifyReuseCursorTurns::lst::Cons>((*_write)->v_mut()).a1;
      _own = std::move(_rs.next);
      cur_l = _own.get();
      continue;
    }
  }
  return std::move(*_head);
}

bool Nat::even(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return false;
    }
    uint64_t n_ = n0 - 1;
    n = n_;
  }
  return true;
}
