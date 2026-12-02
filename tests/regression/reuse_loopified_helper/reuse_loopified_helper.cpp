#include "reuse_loopified_helper.h"

ReuseLoopifiedHelper::tree
ReuseLoopifiedHelper::bump_root(ReuseLoopifiedHelper::tree t) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (t.v().index() == 1) {
    if (t.v().unique()) {
      ReuseLoopifiedHelper::tree l = std::move(
          *crane::get<ReuseLoopifiedHelper::tree::Node>(t.v_mut()).a0);
      uint64_t k =
          std::move(crane::get<ReuseLoopifiedHelper::tree::Node>(t.v_mut()).a1);
      ReuseLoopifiedHelper::tree r = std::move(
          *crane::get<ReuseLoopifiedHelper::tree::Node>(t.v_mut()).a2);
      return tree::node_crane_reuse(std::move(t), std::move(l), k + 1,
                                    std::move(r));
    }
    if (crane::holds_alternative<ReuseLoopifiedHelper::tree::Leaf>(t.v())) {
      return tree::leaf();
    } else {
      const auto &[l, k, r] =
          crane::get<ReuseLoopifiedHelper::tree::Node>(t.v());
      return tree::node(*l, k + 1, *r);
    }
  } else {
    if (crane::holds_alternative<ReuseLoopifiedHelper::tree::Leaf>(t.v())) {
      return tree::leaf();
    } else {
      const auto &[l, k, r] =
          crane::get<ReuseLoopifiedHelper::tree::Node>(t.v());
      return tree::node(*l, k + 1, *r);
    }
  }
}

ReuseLoopifiedHelper::tree
ReuseLoopifiedHelper::insert(uint64_t x, const ReuseLoopifiedHelper::tree &t) {
  // Explicit stack for the non-tail recursion of insert.
  struct _call {
    const ReuseLoopifiedHelper::tree *t;
  };

  struct _after_insert {
    uint64_t k;
    crane::shared_box<ReuseLoopifiedHelper::tree> r;
  };

  struct _after_insert_in_true {
    crane::shared_box<ReuseLoopifiedHelper::tree> l;
    uint64_t k;
  };

  using _frame = std::variant<_call, _after_insert, _after_insert_in_true>;
  ReuseLoopifiedHelper::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const ReuseLoopifiedHelper::tree &t = *t_ptr;
      if (crane::holds_alternative<ReuseLoopifiedHelper::tree::Leaf>(t.v())) {
        _result = tree::node(tree::leaf(), x, tree::leaf());
      } else {
        const auto &[l, k, r] =
            crane::get<ReuseLoopifiedHelper::tree::Node>(t.v());
        if (x < k) {
          _stack.emplace_back(_after_insert{k, r});
          _stack.emplace_back(_call{l.get()});
        } else if (k < x) {
          _stack.emplace_back(_after_insert_in_true{l, k});
          _stack.emplace_back(_call{r.get()});
        } else {
          _result = std::move(t);
        }
      }
    } else if (crane::holds_alternative<_after_insert>(_popped)) {
      auto [k, r] = std::move(crane::get<_after_insert>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(_result), k, *r);
    } else {
      auto [l, k] = std::move(crane::get<_after_insert_in_true>(_popped));
      _stack.pop_back();
      _result = tree::node(*l, k, std::move(_result));
    }
  }
  return _result;
}

uint64_t ReuseLoopifiedHelper::sum(const ReuseLoopifiedHelper::tree &t) {
  // Explicit stack for the non-tail recursion of sum.
  struct _call {
    const ReuseLoopifiedHelper::tree *t;
  };

  struct _after_first_sum {
    uint64_t k;
    const ReuseLoopifiedHelper::tree *r;
  };

  struct _after_second_sum {
    uint64_t k;
    uint64_t sum_l;
  };

  using _frame = std::variant<_call, _after_first_sum, _after_second_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const ReuseLoopifiedHelper::tree &t = *t_ptr;
      if (crane::holds_alternative<ReuseLoopifiedHelper::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, k, r] =
            crane::get<ReuseLoopifiedHelper::tree::Node>(t.v());
        _stack.emplace_back(_after_first_sum{k, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (crane::holds_alternative<_after_first_sum>(_popped)) {
      auto [k, r_ptr] = std::move(crane::get<_after_first_sum>(_popped));
      _stack.pop_back();
      const ReuseLoopifiedHelper::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_sum{k, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [k, sum_l] = std::move(crane::get<_after_second_sum>(_popped));
      _stack.pop_back();
      _result = sum_l + k + _result;
    }
  }
  return _result;
}
