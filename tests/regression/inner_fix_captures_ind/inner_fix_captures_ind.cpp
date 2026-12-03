#include "inner_fix_captures_ind.h"

uint64_t InnerFixCapturesInd::len(const InnerFixCapturesInd::lst &l) {
  std::size_t _pending = 0;
  const InnerFixCapturesInd::lst *cur_l = &l;
  while (const auto *c =
             std::get_if<InnerFixCapturesInd::lst::Cons>(&cur_l->v())) {
    const auto &[_, r] = *c;
    ++_pending;
    cur_l = r.get();
  }
  return _pending;
}

uint64_t InnerFixCapturesInd::outer(const InnerFixCapturesInd::lst &l) {
  // _stack holds the calls still to run and the work left after each.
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
      const InnerFixCapturesInd::lst &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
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
              const InnerFixCapturesInd::lst *cur_m = &m;
              while (
                  const auto *c =
                      std::get_if<InnerFixCapturesInd::lst::Cons>(&cur_m->v())) {
                const auto &[_, s] = *c;
                a = a + len(*r);
                cur_m = s.get();
              }
              return a;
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
  }
  auto _value = lst::nil();
  (_write ? *(*_write =
                  std::make_shared<InnerFixCapturesInd::lst>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t InnerFixCapturesInd::go(uint64_t n) { return outer(mk(n)); }
