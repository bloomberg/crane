#include "loopify_reuse_cursor_reads_field.h"

uint64_t
LoopifyReuseCursorReadsField::len(const LoopifyReuseCursorReadsField::lst &l) {
  std::size_t _pending = 0;
  const LoopifyReuseCursorReadsField::lst *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyReuseCursorReadsField::lst::Cons>(&cur_l->v())) {
    const auto &[_, xs] = *c;
    ++_pending;
    cur_l = xs.get();
  }
  return _pending;
}

uint64_t
LoopifyReuseCursorReadsField::sum(const LoopifyReuseCursorReadsField::lst &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyReuseCursorReadsField::lst *l;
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
      const LoopifyReuseCursorReadsField::lst &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyReuseCursorReadsField::lst::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<LoopifyReuseCursorReadsField::lst::Cons>(l.v());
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

LoopifyReuseCursorReadsField::lst
LoopifyReuseCursorReadsField::pairs(LoopifyReuseCursorReadsField::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseCursorReadsField::lst> _head{};
  crane::rc<LoopifyReuseCursorReadsField::lst> *_write = &_head;
  crane::rc<LoopifyReuseCursorReadsField::lst> _own =
      crane::rc<LoopifyReuseCursorReadsField::lst>();
  bool _uniq = true;
  const LoopifyReuseCursorReadsField::lst *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyReuseCursorReadsField::lst::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    auto _read = x + len(*xs);
    auto _rs = crane::reuse_step(_own, _uniq, xs);
    *_write = crane::make_rc_reusing_unchecked(
        std::move(_rs.token),
        LoopifyReuseCursorReadsField::lst::Cons(_read, nullptr));
    _write =
        &std::get<LoopifyReuseCursorReadsField::lst::Cons>((*_write)
                                                               ->v_mut())
            .a1;
    _own = std::move(_rs.next);
    cur_l = _own.get();
  }
  *_write = crane::make_rc<LoopifyReuseCursorReadsField::lst>(lst::nil());
  return std::move(*_head);
}

LoopifyReuseCursorReadsField::lst
LoopifyReuseCursorReadsField::weigh(uint64_t acc,
                                    LoopifyReuseCursorReadsField::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyReuseCursorReadsField::lst> _head{};
  crane::rc<LoopifyReuseCursorReadsField::lst> *_write = &_head;
  crane::rc<LoopifyReuseCursorReadsField::lst> _own =
      crane::rc<LoopifyReuseCursorReadsField::lst>();
  bool _uniq = true;
  const LoopifyReuseCursorReadsField::lst *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyReuseCursorReadsField::lst::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    auto _read = len(*xs);
    auto _rs = crane::reuse_step(_own, _uniq, xs);
    *_write = crane::make_rc_reusing_unchecked(
        std::move(_rs.token),
        LoopifyReuseCursorReadsField::lst::Cons(x * acc, nullptr));
    _write =
        &std::get<LoopifyReuseCursorReadsField::lst::Cons>((*_write)
                                                               ->v_mut())
            .a1;
    acc = _read;
    _own = std::move(_rs.next);
    cur_l = _own.get();
  }
  *_write = crane::make_rc<LoopifyReuseCursorReadsField::lst>(lst::nil());
  return std::move(*_head);
}
