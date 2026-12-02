#include "mem_safety_probe14.h"

uint64_t MemSafetyProbe14::sum_fns(
    const MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>> &l) {
  // Explicit stack for the non-tail recursion of sum_fns.
  struct _call {
    const MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>> *l;
  };

  struct _after_sum_fns {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_sum_fns>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            l.v());
        _stack.emplace_back(_after_sum_fns{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_sum_fns>(_popped));
      _stack.pop_back();
      _result = f(UINT64_C(0)) + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe14::capture_then_match(MemSafetyProbe14::tree t) {
  crane::fn<uint64_t(uint64_t)> f =
      [=](uint64_t n) { return t.tree_sum() + n; };
  if (std::holds_alternative<MemSafetyProbe14::tree::Leaf>(t.v_mut())) {
    return f(UINT64_C(0));
  } else {
    auto &[l, v, r] = std::get<MemSafetyProbe14::tree::Node>(t.v_mut());
    return f(std::move(v)) + l->tree_sum() + r->tree_sum();
  }
}

MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe14::tree_level_fns(const MemSafetyProbe14::tree &t,
                                 uint64_t depth) {
  // Explicit stack for the non-tail recursion of tree_level_fns.
  struct _call {
    uint64_t depth;
    const MemSafetyProbe14::tree *t;
  };

  struct _after_first_tree_level_fns {
    uint64_t depth;
    std::shared_ptr<MemSafetyProbe14::tree> l;
    uint64_t v;
    const MemSafetyProbe14::tree *r;
  };

  struct _after_second_tree_level_fns {
    uint64_t depth;
    uint64_t v;
    const MemSafetyProbe14::tree *r;
    MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>> tree_level_fns_result;
    std::shared_ptr<MemSafetyProbe14::tree> l;
  };

  using _frame = std::variant<_call, _after_first_tree_level_fns,
                              _after_second_tree_level_fns>;
  MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{depth, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [depth, t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe14::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe14::tree::Leaf>(t.v())) {
        _result = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe14::tree::Node>(t.v());
        const MemSafetyProbe14::tree &l_value = *l;
        const MemSafetyProbe14::tree &r_value = *r;
        _stack.emplace_back(_after_first_tree_level_fns{depth, l, v, r.get()});
        _stack.emplace_back(_call{UINT64_C(1) + depth, l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_level_fns>(_popped)) {
      auto [depth, l, v, r_ptr] =
          std::move(std::get<_after_first_tree_level_fns>(_popped));
      _stack.pop_back();
      const MemSafetyProbe14::tree &r = *r_ptr;
      const MemSafetyProbe14::tree &l_value = *l;
      const MemSafetyProbe14::tree &r_value = r;
      _stack.emplace_back(_after_second_tree_level_fns{
          depth, v, &r, std::move(_result), std::move(l)});
      _stack.emplace_back(_call{UINT64_C(1) + depth, &r_value});
    } else {
      auto [depth, v, r_ptr, tree_level_fns_result, l] =
          std::move(std::get<_after_second_tree_level_fns>(_popped));
      _stack.pop_back();
      const MemSafetyProbe14::tree &r = *r_ptr;
      const MemSafetyProbe14::tree &l_value = *l;
      const MemSafetyProbe14::tree &r_value = r;
      _result = mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
          [=](uint64_t n) { return depth * UINT64_C(100) + v + n; },
          mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
              [=, l_value = l_value, r_value = r_value](uint64_t n) {
                return l_value.tree_sum() + r_value.tree_sum() + n;
              },
              tree_level_fns_result.mylist_append(std::move(_result))));
    }
  }
  return _result;
}

MemSafetyProbe14::tree MemSafetyProbe14::make_balanced(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe14::tree> _root{};
  std::shared_ptr<MemSafetyProbe14::tree> *_write = nullptr;
  while (n != 0) {
    auto _cell = MemSafetyProbe14::tree::Node(
        nullptr, n, std::make_shared<MemSafetyProbe14::tree>(tree::leaf()));
    MemSafetyProbe14::tree &_node =
        _write ? *(*_write = std::make_shared<MemSafetyProbe14::tree>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<MemSafetyProbe14::tree::Node>(_node.v_mut()).a0;
    --n;
    continue;
  }
  auto _value = tree::leaf();
  (_write ? *(*_write =
                  std::make_shared<MemSafetyProbe14::tree>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe14::collect_closures(const MemSafetyProbe14::tree &t) {
  // Explicit stack for the non-tail recursion of collect_closures.
  struct _call {
    const MemSafetyProbe14::tree *t;
  };

  struct _after_first_collect_closures {
    uint64_t v;
    const MemSafetyProbe14::tree *r;
  };

  struct _after_second_collect_closures {
    uint64_t v;
    MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>> collect_closures_l_value;
  };

  using _frame = std::variant<_call, _after_first_collect_closures,
                              _after_second_collect_closures>;
  MemSafetyProbe14::mylist<crane::fn<uint64_t(uint64_t)>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe14::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe14::tree::Leaf>(t.v())) {
        _result = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe14::tree::Node>(t.v());
        const MemSafetyProbe14::tree &l_value = *l;
        const MemSafetyProbe14::tree &r_value = *r;
        _stack.emplace_back(_after_first_collect_closures{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_collect_closures>(_popped)) {
      auto [v, r_ptr] =
          std::move(std::get<_after_first_collect_closures>(_popped));
      _stack.pop_back();
      const MemSafetyProbe14::tree &r = *r_ptr;
      const MemSafetyProbe14::tree &r_value = r;
      _stack.emplace_back(_after_second_collect_closures{v,
                                                         std::move(_result)});
      _stack.emplace_back(_call{&r_value});
    } else {
      auto [v, collect_closures_l_value] =
          std::move(std::get<_after_second_collect_closures>(_popped));
      _stack.pop_back();
      _result = mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
          [=](uint64_t n) { return v + n; },
          collect_closures_l_value.mylist_append(std::move(_result)));
    }
  }
  return _result;
}
