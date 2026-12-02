#include "loopify_operand_match_call.h"

uint64_t
LoopifyOperandMatchCall::depthish(const LoopifyOperandMatchCall::tree &t) {
  // Explicit stack for the non-tail recursion of depthish.
  struct _call {
    const LoopifyOperandMatchCall::tree *t;
  };

  struct _after_depthish {};

  struct _after_first_depthish {
    const LoopifyOperandMatchCall::tree *r;
  };

  struct _after_second_depthish {
    uint64_t depthish_l;
  };

  using _frame = std::variant<_call, _after_depthish, _after_first_depthish,
                              _after_second_depthish>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyOperandMatchCall::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyOperandMatchCall::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, r] =
            std::get<LoopifyOperandMatchCall::tree::Node>(t.v());
        auto &&_sv = *l;
        if (std::holds_alternative<LoopifyOperandMatchCall::tree::Leaf>(_sv.v())) {
          _stack.emplace_back(_after_depthish{});
          _stack.emplace_back(_call{r.get()});
        } else {
          _stack.emplace_back(_after_first_depthish{r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      }
    } else if (std::holds_alternative<_after_depthish>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else if (std::holds_alternative<_after_first_depthish>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_depthish>(_popped));
      _stack.pop_back();
      const LoopifyOperandMatchCall::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_depthish{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [depthish_l] = std::move(std::get<_after_second_depthish>(_popped));
      _stack.pop_back();
      _result = depthish_l + _result + 1;
    }
  }
  return _result;
}

LoopifyOperandMatchCall::tree
LoopifyOperandMatchCall::mirror(const LoopifyOperandMatchCall::tree &t) {
  // Explicit stack for the non-tail recursion of mirror.
  struct _call {
    const LoopifyOperandMatchCall::tree *t;
  };

  struct _after_first_mirror {
    const LoopifyOperandMatchCall::tree *l;
  };

  struct _after_second_mirror {
    LoopifyOperandMatchCall::tree mirror_l;
  };

  struct _after_first_mirror_in_Node {
    const LoopifyOperandMatchCall::tree *l;
  };

  struct _after_second_mirror_in_Node {
    LoopifyOperandMatchCall::tree mirror_r;
  };

  using _frame =
      std::variant<_call, _after_first_mirror, _after_second_mirror,
                   _after_first_mirror_in_Node, _after_second_mirror_in_Node>;
  LoopifyOperandMatchCall::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyOperandMatchCall::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyOperandMatchCall::tree::Leaf>(t.v())) {
        _result = tree::leaf();
      } else {
        const auto &[l, r] =
            std::get<LoopifyOperandMatchCall::tree::Node>(t.v());
        auto &&_sv = *r;
        if (std::holds_alternative<LoopifyOperandMatchCall::tree::Leaf>(_sv.v())) {
          _stack.emplace_back(_after_first_mirror{l.get()});
          _stack.emplace_back(_call{l.get()});
        } else {
          _stack.emplace_back(_after_first_mirror_in_Node{l.get()});
          _stack.emplace_back(_call{r.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_mirror>(_popped)) {
      auto [l_ptr] = std::move(std::get<_after_first_mirror>(_popped));
      _stack.pop_back();
      const LoopifyOperandMatchCall::tree &l = *l_ptr;
      _stack.emplace_back(_after_second_mirror{std::move(_result)});
      _stack.emplace_back(_call{&l});
    } else if (std::holds_alternative<_after_second_mirror>(_popped)) {
      auto [mirror_l] = std::move(std::get<_after_second_mirror>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(mirror_l), std::move(_result));
    } else if (std::holds_alternative<_after_first_mirror_in_Node>(_popped)) {
      auto [l_ptr] = std::move(std::get<_after_first_mirror_in_Node>(_popped));
      _stack.pop_back();
      const LoopifyOperandMatchCall::tree &l = *l_ptr;
      _stack.emplace_back(_after_second_mirror_in_Node{std::move(_result)});
      _stack.emplace_back(_call{&l});
    } else {
      auto [mirror_r] =
          std::move(std::get<_after_second_mirror_in_Node>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(mirror_r), std::move(_result));
    }
  }
  return _result;
}

uint64_t LoopifyOperandMatchCall::size(const LoopifyOperandMatchCall::tree &t) {
  // Explicit stack for the non-tail recursion of size.
  struct _call {
    const LoopifyOperandMatchCall::tree *t;
  };

  struct _after_first_size {
    const LoopifyOperandMatchCall::tree *r;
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
      const LoopifyOperandMatchCall::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyOperandMatchCall::tree::Leaf>(t.v())) {
        _result = 1;
      } else {
        const auto &[l, r] =
            std::get<LoopifyOperandMatchCall::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_size>(_popped));
      _stack.pop_back();
      const LoopifyOperandMatchCall::tree &r = *r_ptr;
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

LoopifyOperandMatchCall::tree LoopifyOperandMatchCall::comb(uint64_t n) {
  // Explicit stack for the non-tail recursion of comb.
  struct _call {
    uint64_t n;
  };

  struct _after_first_comb {
    uint64_t m;
  };

  struct _after_second_comb {
    LoopifyOperandMatchCall::tree comb_k;
  };

  using _frame = std::variant<_call, _after_first_comb, _after_second_comb>;
  LoopifyOperandMatchCall::tree _result{};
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
