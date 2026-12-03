#include "loopify_accumulator_read_elsewhere.h"

uint64_t LoopifyAccumulatorReadElsewhere::size(
    const LoopifyAccumulatorReadElsewhere::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyAccumulatorReadElsewhere::tree *t;
  };

  struct _after_first_size {
    const LoopifyAccumulatorReadElsewhere::tree *r;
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
      const LoopifyAccumulatorReadElsewhere::tree &t =
          *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyAccumulatorReadElsewhere::tree::Leaf>(
              t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] =
            std::get<LoopifyAccumulatorReadElsewhere::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      const LoopifyAccumulatorReadElsewhere::tree &r =
          *std::get<_after_first_size>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_size{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [size_l] = std::move(std::get<_after_second_size>(_popped));
      _stack.pop_back();
      _result = size_l + UINT64_C(1) + _result;
    }
  }
  return _result;
}

uint64_t LoopifyAccumulatorReadElsewhere::keys(
    const LoopifyAccumulatorReadElsewhere::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyAccumulatorReadElsewhere::tree *t;
  };

  struct _after_first_keys {
    uint64_t x;
    const LoopifyAccumulatorReadElsewhere::tree *r;
  };

  struct _after_second_keys {
    uint64_t x;
    uint64_t keys_l;
  };

  using _frame = std::variant<_call, _after_first_keys, _after_second_keys>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyAccumulatorReadElsewhere::tree &t =
          *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyAccumulatorReadElsewhere::tree::Leaf>(
              t.v())) {
        _result = 0;
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyAccumulatorReadElsewhere::tree::Node>(t.v());
        _stack.emplace_back(_after_first_keys{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_keys>(_popped)) {
      const LoopifyAccumulatorReadElsewhere::tree &r =
          *std::get<_after_first_keys>(_popped).r;
      auto [x, _] = std::move(std::get<_after_first_keys>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_keys{x, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, keys_l] = std::move(std::get<_after_second_keys>(_popped));
      _stack.pop_back();
      _result = keys_l + x + _result;
    }
  }
  return _result;
}

LoopifyAccumulatorReadElsewhere::tree LoopifyAccumulatorReadElsewhere::grow(
    uint64_t n, LoopifyAccumulatorReadElsewhere::tree acc) {
  LoopifyAccumulatorReadElsewhere::tree cur_acc = std::move(acc);
  while (n != 0) {
    --n;
    cur_acc = tree::node(std::move(cur_acc), n, tree::leaf());
  }
  return cur_acc;
}

std::pair<uint64_t, LoopifyAccumulatorReadElsewhere::tree>
LoopifyAccumulatorReadElsewhere::grow_counted(
    uint64_t n, const LoopifyAccumulatorReadElsewhere::tree &acc,
    uint64_t count) {
  LoopifyAccumulatorReadElsewhere::tree cur_acc = acc;
  while (n != 0) {
    --n;
    LoopifyAccumulatorReadElsewhere::tree _next_acc =
        tree::node(cur_acc, n, cur_acc);
    count = count + size(cur_acc);
    cur_acc = std::move(_next_acc);
  }
  return std::make_pair(count, cur_acc);
}

LoopifyAccumulatorReadElsewhere::tree LoopifyAccumulatorReadElsewhere::graft(
    const LoopifyAccumulatorReadElsewhere::tree &t,
    LoopifyAccumulatorReadElsewhere::tree acc) {
  LoopifyAccumulatorReadElsewhere::tree cur_acc = std::move(acc);
  const LoopifyAccumulatorReadElsewhere::tree *cur_t = &t;
  while (
      const auto *n =
          std::get_if<LoopifyAccumulatorReadElsewhere::tree::Node>(&cur_t->v())) {
    const auto &[l, x, r] = *n;
    cur_acc = tree::node(std::move(cur_acc), x, crane::shared_child(l));
    cur_t = r.get();
  }
  return cur_acc;
}
