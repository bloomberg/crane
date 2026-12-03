#include "loopify_shadow_from_reference.h"

uint64_t
LoopifyShadowFromReference::suml(const LoopifyShadowFromReference::lst &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyShadowFromReference::lst *l;
  };

  struct _after_suml {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_suml>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyShadowFromReference::lst &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyShadowFromReference::lst::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, t] =
            std::get<LoopifyShadowFromReference::lst::Cons>(l.v());
        _stack.emplace_back(_after_suml{x});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_suml>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

LoopifyShadowFromReference::lst
LoopifyShadowFromReference::g(LoopifyShadowFromReference::lst l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<LoopifyShadowFromReference::lst> _head{};
  crane::rc<LoopifyShadowFromReference::lst> *_write = &_head;
  crane::rc<LoopifyShadowFromReference::lst> _own =
      crane::rc<LoopifyShadowFromReference::lst>();
  bool _uniq = true;
  const LoopifyShadowFromReference::lst *cur_l = &l;
  while (const auto *c =
             std::get_if<LoopifyShadowFromReference::lst::Cons>(&cur_l->v())) {
    const auto &[x, t] = *c;
    const LoopifyShadowFromReference::lst &t_value = *t;
    auto _read = twice(
        [=, t_value = t_value](uint64_t y) {
          return suml(lst::cons(y, t_value));
        },
        x);
    auto _rs = crane::reuse_step(_own, _uniq, t);
    *_write = crane::make_rc_reusing_unchecked(
        std::move(_rs.token),
        LoopifyShadowFromReference::lst::Cons(_read, nullptr));
    _write =
        &std::get<LoopifyShadowFromReference::lst::Cons>((*_write)->v_mut()).a1;
    _own = std::move(_rs.next);
    cur_l = _own.get();
  }
  *_write = crane::make_rc<LoopifyShadowFromReference::lst>(lst::nil());
  return std::move(*_head);
}

LoopifyShadowFromReference::lst LoopifyShadowFromReference::upto(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyShadowFromReference::lst> _root{};
  crane::rc<LoopifyShadowFromReference::lst> *_write = nullptr;
  while (n != 0) {
    auto _cell = LoopifyShadowFromReference::lst::Cons(n, nullptr);
    LoopifyShadowFromReference::lst &_node =
        _write ? *(*_write = crane::make_rc<LoopifyShadowFromReference::lst>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyShadowFromReference::lst::Cons>(_node.v_mut()).a1;
    --n;
  }
  auto _value = lst::nil();
  (_write ? *(*_write = crane::make_rc<LoopifyShadowFromReference::lst>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
