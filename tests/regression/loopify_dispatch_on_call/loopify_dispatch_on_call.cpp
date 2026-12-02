#include "loopify_dispatch_on_call.h"

bool LoopifyDispatchOnCall::parity(const LoopifyDispatchOnCall::tree &t) {
  // Explicit stack for the non-tail recursion of parity.
  struct _call {
    const LoopifyDispatchOnCall::tree *t;
  };

  struct _after_first_parity {
    const LoopifyDispatchOnCall::tree *r;
  };

  struct _after_second_parity {};

  using _frame = std::variant<_call, _after_first_parity, _after_second_parity>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyDispatchOnCall::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyDispatchOnCall::tree::Leaf>(t.v())) {
        _result = true;
      } else {
        const auto &[l, r] = std::get<LoopifyDispatchOnCall::tree::Node>(t.v());
        _stack.emplace_back(_after_first_parity{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_parity>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_parity>(_popped));
      _stack.pop_back();
      const LoopifyDispatchOnCall::tree &r = *r_ptr;
      if (_result) {
        _stack.emplace_back(_after_second_parity{});
      }
      _stack.emplace_back(_call{&r});
    } else {
      _stack.pop_back();
      _result = !_result;
    }
  }
  return _result;
}

LoopifyDispatchOnCall::tree
LoopifyDispatchOnCall::graft(const LoopifyDispatchOnCall::tree &t) {
  // Explicit stack for the non-tail recursion of graft.
  struct _call {
    const LoopifyDispatchOnCall::tree *t;
  };

  struct _after_first_graft {
    const LoopifyDispatchOnCall::tree *r;
  };

  struct _after_second_graft {};

  struct _after_second_graft_in_Node {
    std::shared_ptr<LoopifyDispatchOnCall::tree> a;
    std::shared_ptr<LoopifyDispatchOnCall::tree> b;
  };

  using _frame = std::variant<_call, _after_first_graft, _after_second_graft,
                              _after_second_graft_in_Node>;
  LoopifyDispatchOnCall::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyDispatchOnCall::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyDispatchOnCall::tree::Leaf>(t.v())) {
        _result = tree::leaf();
      } else {
        const auto &[l, r] = std::get<LoopifyDispatchOnCall::tree::Node>(t.v());
        _stack.emplace_back(_after_first_graft{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_graft>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_graft>(_popped));
      _stack.pop_back();
      const LoopifyDispatchOnCall::tree &r = *r_ptr;
      LoopifyDispatchOnCall::tree _tmp3 = std::move(_result);
      if (std::holds_alternative<LoopifyDispatchOnCall::tree::Leaf>(
              _tmp3.v_mut())) {
        _stack.emplace_back(_after_second_graft{});
        _stack.emplace_back(_call{&r});
      } else {
        auto &[a, b] =
            std::get<LoopifyDispatchOnCall::tree::Node>(_tmp3.v_mut());
        _stack.emplace_back(_after_second_graft_in_Node{a, b});
        _stack.emplace_back(_call{&r});
      }
    } else if (std::holds_alternative<_after_second_graft>(_popped)) {
      _stack.pop_back();
      _result = tree::node(std::move(_result), tree::leaf());
    } else {
      auto [a, b] = std::move(std::get<_after_second_graft_in_Node>(_popped));
      _stack.pop_back();
      _result = tree::node(
          std::move(_result),
          tree::node(crane::shared_child(b), crane::shared_child(a)));
    }
  }
  return _result;
}

uint64_t LoopifyDispatchOnCall::size(const LoopifyDispatchOnCall::tree &t) {
  // Explicit stack for the non-tail recursion of size.
  struct _call {
    const LoopifyDispatchOnCall::tree *t;
  };

  struct _after_first_size {
    const LoopifyDispatchOnCall::tree *r;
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
      const LoopifyDispatchOnCall::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyDispatchOnCall::tree::Leaf>(t.v())) {
        _result = 1;
      } else {
        const auto &[l, r] = std::get<LoopifyDispatchOnCall::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_size>(_popped));
      _stack.pop_back();
      const LoopifyDispatchOnCall::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_size{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [size_l] = std::move(std::get<_after_second_size>(_popped));
      _stack.pop_back();
      _result = size_l + _result;
    }
  }
  return _result;
}

LoopifyDispatchOnCall::tree LoopifyDispatchOnCall::comb(uint64_t n) {
  // Explicit stack for the non-tail recursion of comb.
  struct _call {
    uint64_t n;
  };

  struct _after_first_comb {
    uint64_t m;
  };

  struct _after_second_comb {
    LoopifyDispatchOnCall::tree comb_k;
  };

  using _frame = std::variant<_call, _after_first_comb, _after_second_comb>;
  LoopifyDispatchOnCall::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = tree::leaf();
      } else {
        uint64_t k = n - 1;
        if (k == 0) {
          _result = tree::node(tree::leaf(), tree::leaf());
        } else {
          uint64_t m = k - 1;
          _stack.emplace_back(_after_first_comb{m});
          _stack.emplace_back(_call{k});
        }
      }
    } else if (std::holds_alternative<_after_first_comb>(_popped)) {
      auto [m] = std::move(std::get<_after_first_comb>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_comb{std::move(_result)});
      _stack.emplace_back(_call{m});
    } else {
      auto [comb_k] = std::move(std::get<_after_second_comb>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(comb_k),
                           tree::node(tree::leaf(), std::move(_result)));
    }
  }
  return _result;
}
