#include "loopify_inner_fix_self_call.h"

LoopifyInnerFixSelfCall::tree
LoopifyInnerFixSelfCall::node(const LoopifyInnerFixSelfCall::tree &l,
                              uint64_t x,
                              const LoopifyInnerFixSelfCall::tree &r) {
  return tree::node(l, x, r);
}

uint64_t LoopifyInnerFixSelfCall::size(const LoopifyInnerFixSelfCall::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyInnerFixSelfCall::tree *t;
  };

  struct _after_first_size {
    const LoopifyInnerFixSelfCall::tree *r;
  };

  struct _after_second_size {
    uint64_t size_l;
  };

  using _frame = std::variant<_call, _after_first_size, _after_second_size>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyInnerFixSelfCall::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyInnerFixSelfCall::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] =
            std::get<LoopifyInnerFixSelfCall::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      const LoopifyInnerFixSelfCall::tree &r =
          *std::get<_after_first_size>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_size{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [size_l] = std::move(std::get<_after_second_size>(_popped));
      _stack.pop_back();
      _result = size_l + _result + 1;
    }
  }
  return _result;
}

LoopifyInnerFixSelfCall::tree
LoopifyInnerFixSelfCall::add(uint64_t x,
                             const LoopifyInnerFixSelfCall::tree &r) {
  return node(tree::leaf(), x, r);
}

LoopifyInnerFixSelfCall::tree
LoopifyInnerFixSelfCall::join(const LoopifyInnerFixSelfCall::tree &l,
                              uint64_t x,
                              const LoopifyInnerFixSelfCall::tree &x0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyInnerFixSelfCall::tree *x0;
    const LoopifyInnerFixSelfCall::tree *l;
  };

  struct _call_join_aux {
    const LoopifyInnerFixSelfCall::tree *r;
    LoopifyInnerFixSelfCall::tree l;
    std::shared_ptr<LoopifyInnerFixSelfCall::tree> ll;
    std::shared_ptr<LoopifyInnerFixSelfCall::tree> lr;
    uint64_t lx;
    uint64_t x;
  };

  struct _after_join {
    std::shared_ptr<LoopifyInnerFixSelfCall::tree> ll;
    uint64_t lx;
  };

  struct _after_join_aux {
    uint64_t rx;
    std::shared_ptr<LoopifyInnerFixSelfCall::tree> rr;
  };

  using _frame =
      std::variant<_call, _call_join_aux, _after_join, _after_join_aux>;
  LoopifyInnerFixSelfCall::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x0, &l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyInnerFixSelfCall::tree &x0 = *std::get<_call>(_popped).x0;
      const LoopifyInnerFixSelfCall::tree &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyInnerFixSelfCall::tree::Leaf>(l.v())) {
        _result = add(x, x0);
      } else {
        const auto &[ll, lx, lr] =
            std::get<LoopifyInnerFixSelfCall::tree::Node>(l.v());
        _stack.emplace_back(_call_join_aux{&x0, l, ll, lr, lx, x});
      }
    } else if (std::holds_alternative<_call_join_aux>(_popped)) {
      const LoopifyInnerFixSelfCall::tree &r =
          *std::get<_call_join_aux>(_popped).r;
      auto [_, l, ll, lr, lx, x] = std::move(std::get<_call_join_aux>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyInnerFixSelfCall::tree::Leaf>(r.v())) {
        _result = node(l, x, tree::leaf());
      } else {
        const auto &[rl, rx, rr] =
            std::get<LoopifyInnerFixSelfCall::tree::Node>(r.v());
        if (size(*rr) < lx) {
          _stack.emplace_back(_after_join{std::move(ll), lx});
          _stack.emplace_back(_call{&r, crane_raw(lr)});
        } else if (lx < size(*rl)) {
          _stack.emplace_back(_after_join_aux{rx, rr});
          _stack.emplace_back(_call_join_aux{
              rl.get(), std::move(l), std::move(ll), std::move(lr), lx, x});
        } else {
          _result = node(l, x, r);
        }
      }
    } else if (std::holds_alternative<_after_join>(_popped)) {
      auto [ll, lx] = std::move(std::get<_after_join>(_popped));
      _stack.pop_back();
      _result = node(*ll, lx, _result);
    } else {
      auto [rx, rr] = std::move(std::get<_after_join_aux>(_popped));
      _stack.pop_back();
      _result = node(_result, rx, *rr);
    }
  }
  return _result;
}
