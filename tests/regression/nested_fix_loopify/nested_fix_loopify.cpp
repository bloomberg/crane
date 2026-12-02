#include "nested_fix_loopify.h"

uint64_t NestedFixLoopify::outer(const NestedFixLoopify::lst &l) {
  // Explicit stack for the non-tail recursion of outer.
  struct _call {
    const NestedFixLoopify::lst *l;
  };

  struct _after_outer {
    uint64_t x;
    std::shared_ptr<NestedFixLoopify::lst> r;
  };

  using _frame = std::variant<_call, _after_outer>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const NestedFixLoopify::lst &l = *l_ptr;
      if (std::holds_alternative<NestedFixLoopify::lst::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, r] = std::get<NestedFixLoopify::lst::Cons>(l.v());
        _stack.emplace_back(_after_outer{x, r});
        _stack.emplace_back(_call{r.get()});
      }
    } else {
      auto [x, r] = std::move(std::get<_after_outer>(_popped));
      _stack.pop_back();
      _result = [&]() {
        auto inner =
            [&](const NestedFixLoopify::lst &m, uint64_t a) -> uint64_t {
              // Tail recursion as a loop.
              const NestedFixLoopify::lst *cur_m = &m;
              while (true) {
                if (std::holds_alternative<NestedFixLoopify::lst::Nil>(
                        cur_m->v())) {
                  return a;
                } else {
                  const auto &[y, s] =
                      std::get<NestedFixLoopify::lst::Cons>(cur_m->v());
                  a = a + y * x;
                  cur_m = s.get();
                }
              }
            };
        return inner(*r, UINT64_C(0));
      }() + _result;
    }
  }
  return _result;
}

NestedFixLoopify::lst NestedFixLoopify::mk(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<NestedFixLoopify::lst> _root{};
  std::shared_ptr<NestedFixLoopify::lst> *_write = nullptr;
  while (n != 0) {
    auto _cell = NestedFixLoopify::lst::Cons(UINT64_C(2), nullptr);
    NestedFixLoopify::lst &_node =
        _write ? *(*_write = std::make_shared<NestedFixLoopify::lst>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<NestedFixLoopify::lst::Cons>(_node.v_mut()).a1;
    --n;
    continue;
  }
  auto _value = lst::nil();
  (_write ? *(*_write =
                  std::make_shared<NestedFixLoopify::lst>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t NestedFixLoopify::go(uint64_t n) { return outer(mk(n)); }
