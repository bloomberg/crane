#include "loopify_inner_fix_self_call.h"

LoopifyInnerFixSelfCall::tree
LoopifyInnerFixSelfCall::node(const LoopifyInnerFixSelfCall::tree &l,
                              uint64_t x,
                              const LoopifyInnerFixSelfCall::tree &r) {
  return tree::node(l, x, r);
}

uint64_t LoopifyInnerFixSelfCall::size(const LoopifyInnerFixSelfCall::tree &t) {
  // Explicit stack for the non-tail recursion of size.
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
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyInnerFixSelfCall::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyInnerFixSelfCall::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] =
            std::get<LoopifyInnerFixSelfCall::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_size>(_popped));
      _stack.pop_back();
      const LoopifyInnerFixSelfCall::tree &r = *r_ptr;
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
LoopifyInnerFixSelfCall::join(LoopifyInnerFixSelfCall::tree l, uint64_t x,
                              const LoopifyInnerFixSelfCall::tree &x0) {
  // Explicit stack for the non-tail recursion of join.
  struct _call {
    const LoopifyInnerFixSelfCall::tree *x0;
    LoopifyInnerFixSelfCall::tree l;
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
  _stack.emplace_back(_call{&x0, std::move(l)});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x0_ptr, l] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyInnerFixSelfCall::tree &x0 = *x0_ptr;
      if (std::holds_alternative<LoopifyInnerFixSelfCall::tree::Leaf>(l.v_mut())) {
        _result = add(x, x0);
      } else {
        auto &[ll, lx, lr] =
            std::get<LoopifyInnerFixSelfCall::tree::Node>(l.v_mut());
        _stack.emplace_back(_call_join_aux{&x0, l, ll, lr, lx, x});
      }
    } else if (std::holds_alternative<_call_join_aux>(_popped)) {
      auto [r_ptr, l, ll, lr, lx, x] =
          std::move(std::get<_call_join_aux>(_popped));
      _stack.pop_back();
      const LoopifyInnerFixSelfCall::tree &r = *r_ptr;
      if (std::holds_alternative<LoopifyInnerFixSelfCall::tree::Leaf>(r.v())) {
        _result = node(l, x, tree::leaf());
      } else {
        const auto &[rl, rx, rr] =
            std::get<LoopifyInnerFixSelfCall::tree::Node>(r.v());
        if (size(*rr) < lx) {
          _stack.emplace_back(_after_join{std::move(ll), lx});
          _stack.emplace_back(_call{&r, *lr});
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
