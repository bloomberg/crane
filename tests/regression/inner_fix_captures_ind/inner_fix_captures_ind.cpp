#include "inner_fix_captures_ind.h"

uint64_t InnerFixCapturesInd::len(const InnerFixCapturesInd::lst &l) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const InnerFixCapturesInd::lst *cur_l = &l;
  while (true) {
    if (std::holds_alternative<InnerFixCapturesInd::lst::Nil>(cur_l->v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[_, r] = std::get<InnerFixCapturesInd::lst::Cons>(cur_l->v());
      ++_pending;
      cur_l = r.get();
    }
  }
}

uint64_t InnerFixCapturesInd::outer(const InnerFixCapturesInd::lst &l) {
  // Explicit stack for the non-tail recursion of outer.
  struct _call {
    const InnerFixCapturesInd::lst *l;
  };

  struct _after_outer {
    std::shared_ptr<InnerFixCapturesInd::lst> r;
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
      const InnerFixCapturesInd::lst &l = *l_ptr;
      if (std::holds_alternative<InnerFixCapturesInd::lst::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[_, r] = std::get<InnerFixCapturesInd::lst::Cons>(l.v());
        _stack.emplace_back(_after_outer{r});
        _stack.emplace_back(_call{r.get()});
      }
    } else {
      auto [r] = std::move(std::get<_after_outer>(_popped));
      _stack.pop_back();
      _result = [&]() {
        auto inner =
            [&](const InnerFixCapturesInd::lst &m, uint64_t a) -> uint64_t {
              // Tail recursion as a loop.
              const InnerFixCapturesInd::lst *cur_m = &m;
              while (true) {
                if (std::holds_alternative<InnerFixCapturesInd::lst::Nil>(
                        cur_m->v())) {
                  return a;
                } else {
                  const auto &[_, s] =
                      std::get<InnerFixCapturesInd::lst::Cons>(cur_m->v());
                  a = a + len(*r);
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

InnerFixCapturesInd::lst InnerFixCapturesInd::mk(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<InnerFixCapturesInd::lst> _root{};
  std::shared_ptr<InnerFixCapturesInd::lst> *_write = nullptr;
  while (n != 0) {
    auto _cell = InnerFixCapturesInd::lst::Cons(UINT64_C(1), nullptr);
    InnerFixCapturesInd::lst &_node =
        _write ? *(*_write = std::make_shared<InnerFixCapturesInd::lst>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<InnerFixCapturesInd::lst::Cons>(_node.v_mut()).a1;
    --n;
    continue;
  }
  auto _value = lst::nil();
  (_write ? *(*_write =
                  std::make_shared<InnerFixCapturesInd::lst>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t InnerFixCapturesInd::go(uint64_t n) { return outer(mk(n)); }
