#include "mem_safety_probe21.h"

uint64_t MemSafetyProbe21::tree_sum(const MemSafetyProbe21::tree &t) {
  // Explicit stack for the non-tail recursion of tree_sum.
  struct _call {
    const MemSafetyProbe21::tree *t;
  };

  struct _after_first_tree_sum {
    uint64_t v;
    const MemSafetyProbe21::tree *r;
  };

  struct _after_second_tree_sum {
    uint64_t v;
    uint64_t tree_sum_l;
  };

  using _frame =
      std::variant<_call, _after_first_tree_sum, _after_second_tree_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe21::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe21::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe21::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_sum{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_sum>(_popped)) {
      auto [v, r_ptr] = std::move(std::get<_after_first_tree_sum>(_popped));
      _stack.pop_back();
      const MemSafetyProbe21::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_tree_sum{v, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, tree_sum_l] =
          std::move(std::get<_after_second_tree_sum>(_popped));
      _stack.pop_back();
      _result = tree_sum_l + v + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe21::grow_and_sum(const MemSafetyProbe21::tree &t,
                                        uint64_t n) {
  // Tail recursion as a loop.
  MemSafetyProbe21::tree cur_t = t;
  while (n != 0) {
    uint64_t n_ = n - 1;
    cur_t = tree::node(std::move(cur_t), n, tree::leaf());
    n = n_;
  }
  return tree_sum(cur_t);
}

uint64_t MemSafetyProbe21::double_grow(const MemSafetyProbe21::tree &t,
                                       uint64_t n) {
  // Explicit stack for the non-tail recursion of double_grow.
  struct _call {
    uint64_t n;
    MemSafetyProbe21::tree t;
  };

  struct _after_double_grow {
    MemSafetyProbe21::tree t;
  };

  using _frame = std::variant<_call, _after_double_grow>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = tree_sum(t);
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_double_grow{t});
        _stack.emplace_back(
            _call{n_, tree::node(std::move(t), UINT64_C(0), tree::leaf())});
      }
    } else {
      auto [t] = std::move(std::get<_after_double_grow>(_popped));
      _stack.pop_back();
      _result = tree_sum(t) + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe21::branch_grow(const MemSafetyProbe21::tree &t,
                                       uint64_t n) {
  // Explicit stack for the non-tail recursion of branch_grow.
  struct _call {
    uint64_t n;
    MemSafetyProbe21::tree t;
  };

  struct _after_first_branch_grow {
    uint64_t n;
    uint64_t n_;
  };

  struct _after_second_branch_grow {
    uint64_t branch_grow_result;
  };

  using _frame =
      std::variant<_call, _after_first_branch_grow, _after_second_branch_grow>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = tree_sum(t);
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_first_branch_grow{n, n_});
        _stack.emplace_back(_call{n_, std::move(t)});
      }
    } else if (std::holds_alternative<_after_first_branch_grow>(_popped)) {
      auto [n, n_] = std::move(std::get<_after_first_branch_grow>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_branch_grow{_result});
      _stack.emplace_back(_call{n_, tree::node(tree::leaf(), n, tree::leaf())});
    } else {
      auto [branch_grow_result] =
          std::move(std::get<_after_second_branch_grow>(_popped));
      _stack.pop_back();
      _result = branch_grow_result + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe21::embed_grow(const MemSafetyProbe21::tree &t,
                                      uint64_t n) {
  // Tail recursion as a loop.
  MemSafetyProbe21::tree cur_t = t;
  while (n != 0) {
    uint64_t n_ = n - 1;
    cur_t = tree::node(tree::node(cur_t, n, tree::leaf()), UINT64_C(0),
                       tree::node(tree::leaf(), n, cur_t));
    n = n_;
  }
  return tree_sum(cur_t);
}

MemSafetyProbe21::tree MemSafetyProbe21::accum_tree(MemSafetyProbe21::tree acc,
                                                    uint64_t n) {
  // Tail recursion as a loop.
  MemSafetyProbe21::tree cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t n_ = n - 1;
    cur_acc = tree::node(std::move(cur_acc), n, tree::leaf());
    n = n_;
  }
  return cur_acc;
}

uint64_t MemSafetyProbe21::cps_sum(const MemSafetyProbe21::tree &t,
                                   const crane::fn<uint64_t(uint64_t)> &k) {
  // Tail recursion as a loop.
  crane::fn<uint64_t(uint64_t)> cur_k = k;
  const MemSafetyProbe21::tree *cur_t = &t;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe21::tree::Leaf>(cur_t->v())) {
      return cur_k(UINT64_C(0));
    } else {
      const auto &[l, v, r] =
          std::get<MemSafetyProbe21::tree::Node>(cur_t->v());
      const MemSafetyProbe21::tree &l_value = *l;
      const MemSafetyProbe21::tree &r_value = *r;
      cur_k = [=, r_value = r_value](uint64_t lsum) {
        return cps_sum(r_value, [=, cur_k = cur_k](uint64_t rsum) {
          return cur_k(lsum + v + rsum);
        });
      };
      cur_t = &l_value;
    }
  }
}

uint64_t MemSafetyProbe21::weave(const MemSafetyProbe21::tree &t1,
                                 const MemSafetyProbe21::tree &t2, uint64_t n) {
  // Tail recursion as a loop.
  MemSafetyProbe21::tree cur_t2 = t2;
  MemSafetyProbe21::tree cur_t1 = t1;
  while (n != 0) {
    uint64_t n_ = n - 1;
    MemSafetyProbe21::tree _next_t2 = tree::node(cur_t1, n, tree::leaf());
    MemSafetyProbe21::tree _next_t1 = tree::node(cur_t2, n, tree::leaf());
    n = n_;
    cur_t2 = std::move(_next_t2);
    cur_t1 = std::move(_next_t1);
  }
  return tree_sum(cur_t1) + tree_sum(cur_t2);
}

uint64_t MemSafetyProbe21::sum_and_grow(const MemSafetyProbe21::tree &t,
                                        uint64_t n) {
  // Explicit stack for the non-tail recursion of sum_and_grow.
  struct _call {
    uint64_t n;
    MemSafetyProbe21::tree t;
  };

  struct _after_sum_and_grow {
    uint64_t s;
  };

  using _frame = std::variant<_call, _after_sum_and_grow>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = tree_sum(t);
      } else {
        uint64_t n_ = n - 1;
        uint64_t s = tree_sum(t);
        _stack.emplace_back(_after_sum_and_grow{s});
        _stack.emplace_back(
            _call{n_, tree::node(std::move(t), s, tree::leaf())});
      }
    } else {
      auto [s] = std::move(std::get<_after_sum_and_grow>(_popped));
      _stack.pop_back();
      _result = s + _result;
    }
  }
  return _result;
}
