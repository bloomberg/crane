#include "loopify_moves_captured_closure.h"

uint64_t
LoopifyMovesCapturedClosure::sumw(uint64_t w,
                                  const LoopifyMovesCapturedClosure::tree &t) {
  crane::fn<uint64_t(uint64_t)> weigh = [=](uint64_t x) { return x * w; };

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMovesCapturedClosure::tree *t0;
  };

  struct _after_first_go {
    uint64_t x;
    const LoopifyMovesCapturedClosure::tree *r;
  };

  struct _after_second_go {
    uint64_t x;
    uint64_t go_l;
  };

  using _frame = std::variant<_call, _after_first_go, _after_second_go>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMovesCapturedClosure::tree &t = *std::get<_call>(_popped).t0;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMovesCapturedClosure::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyMovesCapturedClosure::tree::Node>(t.v());
        _stack.emplace_back(_after_first_go{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_go>(_popped)) {
      const LoopifyMovesCapturedClosure::tree &r =
          *std::get<_after_first_go>(_popped).r;
      auto [x, _] = std::move(std::get<_after_first_go>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_go{x, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, go_l] = std::move(std::get<_after_second_go>(_popped));
      _stack.pop_back();
      _result = go_l + weigh(x) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyMovesCapturedClosure::sumw_list(uint64_t w,
                                                const List<uint64_t> &l) {
  crane::fn<uint64_t(uint64_t)> weigh = [=](uint64_t x) { return x * w; };

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l0;
  };

  struct _after_go {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_go>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l0;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, t] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_go{x});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_go>(_popped));
      _stack.pop_back();
      _result = weigh(x) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyMovesCapturedClosure::sumw_acc(uint64_t w,
                                               const List<uint64_t> &l) {
  crane::fn<uint64_t(uint64_t)> weigh = [=](uint64_t x) { return x * w; };
  uint64_t acc = 0;
  uint64_t cur_acc = acc;
  const List<uint64_t> *cur_l0 = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l0->v())) {
    const auto &[x, t] = *c;
    cur_acc = cur_acc + weigh(x);
    cur_l0 = t.get();
  }
  return cur_acc;
}
