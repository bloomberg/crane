#include "mem_safety_probe18.h"

uint64_t
MemSafetyProbe18::sum_list(const MemSafetyProbe18::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_list.
  struct _call {
    const MemSafetyProbe18::mylist<uint64_t> *l;
  };

  struct _after_sum_list {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_list>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe18::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe18::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe18::mylist<uint64_t>::Mycons>(l.v());
        _stack.emplace_back(_after_sum_list{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_list>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

MemSafetyProbe18::tree
MemSafetyProbe18::fold_left_tree(const MemSafetyProbe18::mylist<uint64_t> &l,
                                 MemSafetyProbe18::tree acc) {
  // Tail recursion as a loop.
  MemSafetyProbe18::tree cur_acc = std::move(acc);
  const MemSafetyProbe18::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe18::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      return cur_acc;
    } else {
      const auto &[x, xs] =
          std::get<MemSafetyProbe18::mylist<uint64_t>::Mycons>(cur_l->v());
      cur_acc = tree::node(std::move(cur_acc), x, tree::leaf());
      cur_l = xs.get();
    }
  }
}

MemSafetyProbe18::mylist<MemSafetyProbe18::tree>
MemSafetyProbe18::build_tree_list(const MemSafetyProbe18::tree &t, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe18::mylist<MemSafetyProbe18::tree>> _root{};
  std::shared_ptr<MemSafetyProbe18::mylist<MemSafetyProbe18::tree>> *_write =
      nullptr;
  while (n != 0) {
    auto _cell = MemSafetyProbe18::mylist<MemSafetyProbe18::tree>::Mycons(
        tree::node(t, n, tree::leaf()), nullptr);
    MemSafetyProbe18::mylist<MemSafetyProbe18::tree> &_node =
        _write ? *(*_write = std::make_shared<
                       MemSafetyProbe18::mylist<MemSafetyProbe18::tree>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<MemSafetyProbe18::mylist<MemSafetyProbe18::tree>::Mycons>(
            _node.v_mut())
            .a1;
    --n;
    continue;
  }
  auto _value = mylist<MemSafetyProbe18::tree>::mynil();
  (_write ? *(*_write = std::make_shared<
                  MemSafetyProbe18::mylist<MemSafetyProbe18::tree>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t MemSafetyProbe18::sum_tree_list(
    const MemSafetyProbe18::mylist<MemSafetyProbe18::tree> &l) {
  // Explicit stack for the non-tail recursion of sum_tree_list.
  struct _call {
    const MemSafetyProbe18::mylist<MemSafetyProbe18::tree> *l;
  };

  struct _after_sum_tree_list {
    MemSafetyProbe18::tree t;
  };

  using _frame = std::variant<_call, _after_sum_tree_list>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe18::mylist<MemSafetyProbe18::tree> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe18::mylist<MemSafetyProbe18::tree>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, rest] =
            std::get<MemSafetyProbe18::mylist<MemSafetyProbe18::tree>::Mycons>(
                l.v());
        _stack.emplace_back(_after_sum_tree_list{t});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [t] = std::move(std::get<_after_sum_tree_list>(_popped));
      _stack.pop_back();
      _result = t.tree_sum() + _result;
    }
  }
  return _result;
}
