#include "mem_safety_probe13.h"

uint64_t
MemSafetyProbe13::sum_list(const MemSafetyProbe13::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_list.
  struct _call {
    const MemSafetyProbe13::mylist<uint64_t> *l;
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
      const MemSafetyProbe13::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe13::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe13::mylist<uint64_t>::Mycons>(l.v());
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

std::pair<MemSafetyProbe13::mylist<uint64_t>,
          MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>>
MemSafetyProbe13::tree_vals_and_fns(const MemSafetyProbe13::tree &t) {
  // Explicit stack for the non-tail recursion of tree_vals_and_fns.
  struct _call {
    const MemSafetyProbe13::tree *t;
  };

  struct _after_first_tree_vals_and_fns {
    std::shared_ptr<MemSafetyProbe13::tree> l;
    uint64_t v;
    const MemSafetyProbe13::tree *r;
  };

  struct _after_second_tree_vals_and_fns {
    uint64_t v;
    const MemSafetyProbe13::tree *r;
    std::shared_ptr<MemSafetyProbe13::tree> l;
    MemSafetyProbe13::mylist<uint64_t> lvals;
    MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>> lfns;
  };

  using _frame = std::variant<_call, _after_first_tree_vals_and_fns,
                              _after_second_tree_vals_and_fns>;
  std::pair<MemSafetyProbe13::mylist<uint64_t>,
            MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe13::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe13::tree::Leaf>(t.v())) {
        _result =
            std::make_pair(mylist<uint64_t>::mynil(),
                           mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe13::tree::Node>(t.v());
        const MemSafetyProbe13::tree &l_value = *l;
        const MemSafetyProbe13::tree &r_value = *r;
        _stack.emplace_back(_after_first_tree_vals_and_fns{l, v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_vals_and_fns>(_popped)) {
      auto [l, v, r_ptr] =
          std::move(std::get<_after_first_tree_vals_and_fns>(_popped));
      _stack.pop_back();
      const MemSafetyProbe13::tree &r = *r_ptr;
      const MemSafetyProbe13::tree &l_value = *l;
      const MemSafetyProbe13::tree &r_value = r;
      auto [lvals, lfns] = std::move(_result);
      _stack.emplace_back(_after_second_tree_vals_and_fns{
          v, &r, std::move(l), std::move(lvals), std::move(lfns)});
      _stack.emplace_back(_call{&r_value});
    } else {
      auto [v, r_ptr, l, lvals, lfns] =
          std::move(std::get<_after_second_tree_vals_and_fns>(_popped));
      _stack.pop_back();
      const MemSafetyProbe13::tree &r = *r_ptr;
      const MemSafetyProbe13::tree &l_value = *l;
      const MemSafetyProbe13::tree &r_value = r;
      auto [rvals, rfns] = std::move(_result);
      crane::fn<uint64_t(uint64_t)> f =
          [=, l_value = l_value, r_value = r_value](uint64_t n) {
            return l_value.tree_sum() + r_value.tree_sum() + n;
          };
      _result = std::make_pair(
          mylist<uint64_t>::mycons(v, lvals.app(std::move(rvals))),
          mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
              std::move(f), lfns.app(std::move(rfns))));
    }
  }
  return _result;
}

MemSafetyProbe13::tree MemSafetyProbe13::make_deep(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe13::tree> _root{};
  std::shared_ptr<MemSafetyProbe13::tree> *_write = nullptr;
  while (n != 0) {
    auto _cell = MemSafetyProbe13::tree::Node(
        nullptr, n, std::make_shared<MemSafetyProbe13::tree>(tree::leaf()));
    MemSafetyProbe13::tree &_node =
        _write ? *(*_write = std::make_shared<MemSafetyProbe13::tree>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<MemSafetyProbe13::tree::Node>(_node.v_mut()).a0;
    --n;
    continue;
  }
  auto _value = tree::leaf();
  (_write ? *(*_write =
                  std::make_shared<MemSafetyProbe13::tree>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe13::depth_fns(const MemSafetyProbe13::tree &t,
                            uint64_t parent_val) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe13::tree *cur_t = &t;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe13::tree::Leaf>(cur_t->v())) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l, v, _] =
          std::get<MemSafetyProbe13::tree::Node>(cur_t->v());
      const MemSafetyProbe13::tree &l_value = *l;
      crane::fn<uint64_t(uint64_t)> f =
          [=](uint64_t n) { return parent_val + v + n; };
      auto _cell =
          MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              std::move(f), nullptr);
      MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>> &_node =
          _write ? *(*_write = std::make_shared<MemSafetyProbe13::mylist<
                         crane::fn<uint64_t(uint64_t)>>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
              _node.v_mut())
              .a1;
      parent_val = v;
      cur_t = &l_value;
      continue;
    }
  }
  return std::move(*_root);
}

MemSafetyProbe13::ftree
MemSafetyProbe13::tree_to_ftree(const MemSafetyProbe13::tree &t) {
  // Explicit stack for the non-tail recursion of tree_to_ftree.
  struct _call {
    const MemSafetyProbe13::tree *t;
  };

  struct _after_first_tree_to_ftree {
    uint64_t v;
    const MemSafetyProbe13::tree *r;
  };

  struct _after_second_tree_to_ftree {
    uint64_t v;
    MemSafetyProbe13::ftree tree_to_ftree_l_value;
  };

  using _frame = std::variant<_call, _after_first_tree_to_ftree,
                              _after_second_tree_to_ftree>;
  MemSafetyProbe13::ftree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe13::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe13::tree::Leaf>(t.v())) {
        _result = ftree::fleaf();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe13::tree::Node>(t.v());
        const MemSafetyProbe13::tree &l_value = *l;
        const MemSafetyProbe13::tree &r_value = *r;
        _stack.emplace_back(_after_first_tree_to_ftree{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_to_ftree>(_popped)) {
      auto [v, r_ptr] =
          std::move(std::get<_after_first_tree_to_ftree>(_popped));
      _stack.pop_back();
      const MemSafetyProbe13::tree &r = *r_ptr;
      const MemSafetyProbe13::tree &r_value = r;
      _stack.emplace_back(_after_second_tree_to_ftree{v, std::move(_result)});
      _stack.emplace_back(_call{&r_value});
    } else {
      auto [v, tree_to_ftree_l_value] =
          std::move(std::get<_after_second_tree_to_ftree>(_popped));
      _stack.pop_back();
      _result = ftree::fnode(
          std::move(tree_to_ftree_l_value),
          [=](uint64_t n) { return v + n; },
          std::move(_result));
    }
  }
  return _result;
}

MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe13::flatten_tree_fns(const MemSafetyProbe13::tree &t) {
  // Explicit stack for the non-tail recursion of flatten_tree_fns.
  struct _call {
    const MemSafetyProbe13::tree *t;
  };

  struct _after_first_flatten_tree_fns {
    uint64_t v;
    const MemSafetyProbe13::tree *r;
  };

  struct _after_second_flatten_tree_fns {
    uint64_t v;
    MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>> flatten_tree_fns_l_value;
  };

  using _frame = std::variant<_call, _after_first_flatten_tree_fns,
                              _after_second_flatten_tree_fns>;
  MemSafetyProbe13::mylist<crane::fn<uint64_t(uint64_t)>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe13::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe13::tree::Leaf>(t.v())) {
        _result = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe13::tree::Node>(t.v());
        const MemSafetyProbe13::tree &l_value = *l;
        const MemSafetyProbe13::tree &r_value = *r;
        _stack.emplace_back(_after_first_flatten_tree_fns{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_flatten_tree_fns>(_popped)) {
      auto [v, r_ptr] =
          std::move(std::get<_after_first_flatten_tree_fns>(_popped));
      _stack.pop_back();
      const MemSafetyProbe13::tree &r = *r_ptr;
      const MemSafetyProbe13::tree &r_value = r;
      _stack.emplace_back(_after_second_flatten_tree_fns{v,
                                                         std::move(_result)});
      _stack.emplace_back(_call{&r_value});
    } else {
      auto [v, flatten_tree_fns_l_value] =
          std::move(std::get<_after_second_flatten_tree_fns>(_popped));
      _stack.pop_back();
      _result = flatten_tree_fns_l_value.app(
          mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
              [=](uint64_t n) { return v + n; },
              std::move(_result)));
    }
  }
  return _result;
}
