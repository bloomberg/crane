#include "mem_safety_probe27.h"

uint64_t MemSafetyProbe27::tree_sum(const MemSafetyProbe27::tree &t) {
  // Explicit stack for the non-tail recursion of tree_sum.
  struct _call {
    const MemSafetyProbe27::tree *t;
  };

  struct _after_first_tree_sum {
    uint64_t v;
    const MemSafetyProbe27::tree *r;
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
      const MemSafetyProbe27::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe27::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe27::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_sum{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_sum>(_popped)) {
      auto [v, r_ptr] = std::move(std::get<_after_first_tree_sum>(_popped));
      _stack.pop_back();
      const MemSafetyProbe27::tree &r = *r_ptr;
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

uint64_t MemSafetyProbe27::tree_depth(const MemSafetyProbe27::tree &t) {
  // Explicit stack for the non-tail recursion of tree_depth.
  struct _call {
    const MemSafetyProbe27::tree *t;
  };

  struct _after_first_tree_depth {
    const MemSafetyProbe27::tree *r;
  };

  struct _after_second_tree_depth {
    uint64_t tree_depth_l;
  };

  using _frame =
      std::variant<_call, _after_first_tree_depth, _after_second_tree_depth>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe27::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe27::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] = std::get<MemSafetyProbe27::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_depth{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_depth>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_tree_depth>(_popped));
      _stack.pop_back();
      const MemSafetyProbe27::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_tree_depth{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [tree_depth_l] =
          std::move(std::get<_after_second_tree_depth>(_popped));
      _stack.pop_back();
      _result = UINT64_C(1) + std::max(tree_depth_l, _result);
    }
  }
  return _result;
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
MemSafetyProbe27::pair_with_fn(MemSafetyProbe27::tree t) {
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>([=](uint64_t x) {
        return x + tree_sum(t);
      }),
      tree_sum(t));
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
MemSafetyProbe27::cond_pair_fn(MemSafetyProbe27::tree t, bool b) {
  if (b) {
    return std::make_pair(
        crane::fn<uint64_t(uint64_t)>(
            [=, t = std::move(t)](uint64_t x) { return x + tree_sum(t); }),
        UINT64_C(1));
  }
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>(
          [=, t = std::move(t)](uint64_t x) { return x + tree_depth(t); }),
      UINT64_C(2));
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
MemSafetyProbe27::pair_two_trees(MemSafetyProbe27::tree t1,
                                 MemSafetyProbe27::tree t2) {
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>([=, t2 = std::move(t2)](uint64_t x) {
        return x + tree_sum(t1) + tree_sum(t2);
      }),
      tree_sum(t1));
}

std::optional<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe27::opt_tree_fn(MemSafetyProbe27::tree t, bool b) {
  if (b) {
    return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
        crane::fn<uint64_t(uint64_t)>(
            [=, t = std::move(t)](uint64_t x) { return x + tree_sum(t); }));
  }
  return std::optional<crane::fn<uint64_t(uint64_t)>>();
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
MemSafetyProbe27::nested_closure_pair(MemSafetyProbe27::tree t) {
  crane::fn<uint64_t(uint64_t)> f = [=](uint64_t x) { return x + tree_sum(t); };
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>(
          [=, f = std::move(f)](uint64_t x) { return f(f(x)); }),
      tree_sum(t));
}

std::pair<
    std::pair<crane::fn<uint64_t(uint64_t)>, crane::fn<uint64_t(uint64_t)>>,
    uint64_t> MemSafetyProbe27::triple_fns(MemSafetyProbe27::tree t) {
  return std::make_pair(
      std::make_pair(
          crane::fn<uint64_t(uint64_t)>(
              [=](uint64_t x) { return x + tree_sum(t); }),
          crane::fn<uint64_t(uint64_t)>(
              [=](uint64_t x) { return x + tree_depth(t); })),
      tree_sum(t) + tree_depth(t));
}

std::pair<crane::fn<uint64_t(uint64_t)>, MemSafetyProbe27::tree>
MemSafetyProbe27::fn_and_tree(MemSafetyProbe27::tree t) {
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>([=](uint64_t x) {
        return x + tree_sum(t);
      }),
      t);
}

std::pair<std::optional<crane::fn<uint64_t(uint64_t)>>, uint64_t>
MemSafetyProbe27::wrapped_fn(MemSafetyProbe27::tree t, bool b) {
  return std::make_pair(
      b ? std::make_optional<crane::fn<uint64_t(uint64_t)>>(
              crane::fn<uint64_t(uint64_t)>(
                  [=](uint64_t x) { return x + tree_sum(t); }))
        : std::optional<crane::fn<uint64_t(uint64_t)>>(),
      tree_sum(t));
}
