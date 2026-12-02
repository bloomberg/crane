#include "loopify_more_trees.h"

LoopifyMoreTrees::tree
LoopifyMoreTrees::mirror(const LoopifyMoreTrees::tree &t) {
  // Explicit stack for the non-tail recursion of mirror.
  struct _call {
    const LoopifyMoreTrees::tree *t;
  };

  struct _after_first_mirror {
    const LoopifyMoreTrees::tree *l;
    uint64_t x;
  };

  struct _after_second_mirror {
    uint64_t x;
    LoopifyMoreTrees::tree mirror_r;
  };

  using _frame = std::variant<_call, _after_first_mirror, _after_second_mirror>;
  LoopifyMoreTrees::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t.v())) {
        _result = tree::leaf();
      } else {
        const auto &[l, x, r] = std::get<LoopifyMoreTrees::tree::Node>(t.v());
        _stack.emplace_back(_after_first_mirror{l.get(), x});
        _stack.emplace_back(_call{r.get()});
      }
    } else if (std::holds_alternative<_after_first_mirror>(_popped)) {
      auto [l_ptr, x] = std::move(std::get<_after_first_mirror>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &l = *l_ptr;
      _stack.emplace_back(_after_second_mirror{x, std::move(_result)});
      _stack.emplace_back(_call{&l});
    } else {
      auto [x, mirror_r] = std::move(std::get<_after_second_mirror>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(mirror_r), x, std::move(_result));
    }
  }
  return _result;
}

bool LoopifyMoreTrees::same_shape(const LoopifyMoreTrees::tree &t1,
                                  const LoopifyMoreTrees::tree &t2) {
  // Explicit stack for the non-tail recursion of same_shape.
  struct _call {
    const LoopifyMoreTrees::tree *t2;
    const LoopifyMoreTrees::tree *t1;
  };

  struct _after_first_same_shape {
    const LoopifyMoreTrees::tree *r1;
    const LoopifyMoreTrees::tree *r2;
  };

  struct _after_second_same_shape {
    bool same_shape_result;
  };

  using _frame =
      std::variant<_call, _after_first_same_shape, _after_second_same_shape>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t2_ptr, t1_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &t2 = *t2_ptr;
      const LoopifyMoreTrees::tree &t1 = *t1_ptr;
      if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t1.v())) {
        if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t2.v())) {
          _result = true;
        } else {
          _result = false;
        }
      } else {
        const auto &[l1, _, r1] =
            std::get<LoopifyMoreTrees::tree::Node>(t1.v());
        if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t2.v())) {
          _result = false;
        } else {
          const auto &[l2, _, r2] =
              std::get<LoopifyMoreTrees::tree::Node>(t2.v());
          _stack.emplace_back(_after_first_same_shape{r1.get(), r2.get()});
          _stack.emplace_back(_call{l2.get(), l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_same_shape>(_popped)) {
      auto [r1_ptr, r2_ptr] =
          std::move(std::get<_after_first_same_shape>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &r1 = *r1_ptr;
      const LoopifyMoreTrees::tree &r2 = *r2_ptr;
      _stack.emplace_back(_after_second_same_shape{_result});
      _stack.emplace_back(_call{&r2, &r1});
    } else {
      auto [same_shape_result] =
          std::move(std::get<_after_second_same_shape>(_popped));
      _stack.pop_back();
      _result = same_shape_result && _result;
    }
  }
  return _result;
}

List<uint64_t> LoopifyMoreTrees::tree_to_list(const LoopifyMoreTrees::tree &t) {
  // Explicit stack for the non-tail recursion of tree_to_list.
  struct _call {
    const LoopifyMoreTrees::tree *t;
  };

  struct _after_first_tree_to_list {
    uint64_t x;
    const LoopifyMoreTrees::tree *r;
  };

  struct _after_second_tree_to_list {
    uint64_t x;
    List<uint64_t> tree_to_list_l;
  };

  using _frame = std::variant<_call, _after_first_tree_to_list,
                              _after_second_tree_to_list>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[l, x, r] = std::get<LoopifyMoreTrees::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_to_list{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_to_list>(_popped)) {
      auto [x, r_ptr] = std::move(std::get<_after_first_tree_to_list>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_tree_to_list{x, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, tree_to_list_l] =
          std::move(std::get<_after_second_tree_to_list>(_popped));
      _stack.pop_back();
      _result =
          tree_to_list_l.app(List<uint64_t>::cons(x, List<uint64_t>::nil()).app(
              std::move(_result)));
    }
  }
  return _result;
}

bool LoopifyMoreTrees::mirror_equal(const LoopifyMoreTrees::tree &t) {
  return same_shape(t, mirror(t));
}

uint64_t LoopifyMoreTrees::count_nodes(const LoopifyMoreTrees::tree &t) {
  // Explicit stack for the non-tail recursion of count_nodes.
  struct _call {
    const LoopifyMoreTrees::tree *t;
  };

  struct _after_first_count_nodes {
    const LoopifyMoreTrees::tree *r;
  };

  struct _after_second_count_nodes {
    uint64_t count_nodes_l;
  };

  using _frame =
      std::variant<_call, _after_first_count_nodes, _after_second_count_nodes>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] = std::get<LoopifyMoreTrees::tree::Node>(t.v());
        _stack.emplace_back(_after_first_count_nodes{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_count_nodes>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_count_nodes>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_count_nodes{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [count_nodes_l] =
          std::move(std::get<_after_second_count_nodes>(_popped));
      _stack.pop_back();
      _result = UINT64_C(1) + count_nodes_l + _result;
    }
  }
  return _result;
}

LoopifyMoreTrees::tree
LoopifyMoreTrees::tree_max(const LoopifyMoreTrees::tree &t1,
                           const LoopifyMoreTrees::tree &t2) {
  // Explicit stack for the non-tail recursion of tree_max.
  struct _call {
    const LoopifyMoreTrees::tree *t2;
    const LoopifyMoreTrees::tree *t1;
  };

  struct _after_first_tree_max {
    uint64_t x1;
    const LoopifyMoreTrees::tree *r1;
    uint64_t x2;
    const LoopifyMoreTrees::tree *r2;
  };

  struct _after_second_tree_max {
    uint64_t x1;
    uint64_t x2;
    LoopifyMoreTrees::tree tree_max_result;
  };

  using _frame =
      std::variant<_call, _after_first_tree_max, _after_second_tree_max>;
  LoopifyMoreTrees::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t2_ptr, t1_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &t2 = *t2_ptr;
      const LoopifyMoreTrees::tree &t1 = *t1_ptr;
      if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t1.v())) {
        _result = std::move(t2);
      } else {
        const auto &[l1, x1, r1] =
            std::get<LoopifyMoreTrees::tree::Node>(t1.v());
        if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t2.v())) {
          _result = std::move(t1);
        } else {
          const auto &[l2, x2, r2] =
              std::get<LoopifyMoreTrees::tree::Node>(t2.v());
          _stack.emplace_back(_after_first_tree_max{x1, r1.get(), x2,
                                                    r2.get()});
          _stack.emplace_back(_call{l2.get(), l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_tree_max>(_popped)) {
      auto [x1, r1_ptr, x2, r2_ptr] =
          std::move(std::get<_after_first_tree_max>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &r1 = *r1_ptr;
      const LoopifyMoreTrees::tree &r2 = *r2_ptr;
      _stack.emplace_back(_after_second_tree_max{x1, x2, std::move(_result)});
      _stack.emplace_back(_call{&r2, &r1});
    } else {
      auto [x1, x2, tree_max_result] =
          std::move(std::get<_after_second_tree_max>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(tree_max_result), std::max(x1, x2),
                           std::move(_result));
    }
  }
  return _result;
}

uint64_t
LoopifyMoreTrees::sum_of_max_branches(const LoopifyMoreTrees::tree &t) {
  // Explicit stack for the non-tail recursion of sum_of_max_branches.
  struct _call {
    const LoopifyMoreTrees::tree *t;
  };

  struct _after_first_sum_of_max_branches {
    uint64_t x;
    const LoopifyMoreTrees::tree *r;
  };

  struct _after_second_sum_of_max_branches {
    uint64_t x;
    uint64_t sum_of_max_branches_l;
  };

  using _frame = std::variant<_call, _after_first_sum_of_max_branches,
                              _after_second_sum_of_max_branches>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, x, r] = std::get<LoopifyMoreTrees::tree::Node>(t.v());
        _stack.emplace_back(_after_first_sum_of_max_branches{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (
            std::holds_alternative<_after_first_sum_of_max_branches>(_popped)) {
      auto [x, r_ptr] =
          std::move(std::get<_after_first_sum_of_max_branches>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_sum_of_max_branches{x, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, sum_of_max_branches_l] =
          std::move(std::get<_after_second_sum_of_max_branches>(_popped));
      _stack.pop_back();
      _result = x + std::max(sum_of_max_branches_l, _result);
    }
  }
  return _result;
}

LoopifyMoreTrees::tree
LoopifyMoreTrees::insert_bst(uint64_t x, const LoopifyMoreTrees::tree &t) {
  // Explicit stack for the non-tail recursion of insert_bst.
  struct _call {
    const LoopifyMoreTrees::tree *t;
  };

  struct _after_insert_bst {
    uint64_t y;
    std::shared_ptr<LoopifyMoreTrees::tree> r;
  };

  struct _after_insert_bst_in_false {
    std::shared_ptr<LoopifyMoreTrees::tree> l;
    uint64_t y;
  };

  using _frame =
      std::variant<_call, _after_insert_bst, _after_insert_bst_in_false>;
  LoopifyMoreTrees::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMoreTrees::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t.v())) {
        _result = tree::node(tree::leaf(), x, tree::leaf());
      } else {
        const auto &[l, y, r] = std::get<LoopifyMoreTrees::tree::Node>(t.v());
        if (x <= y) {
          _stack.emplace_back(_after_insert_bst{y, r});
          _stack.emplace_back(_call{l.get()});
        } else {
          _stack.emplace_back(_after_insert_bst_in_false{l, y});
          _stack.emplace_back(_call{r.get()});
        }
      }
    } else if (std::holds_alternative<_after_insert_bst>(_popped)) {
      auto [y, r] = std::move(std::get<_after_insert_bst>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(_result), y, crane::shared_child(r));
    } else {
      auto [l, y] = std::move(std::get<_after_insert_bst_in_false>(_popped));
      _stack.pop_back();
      _result = tree::node(crane::shared_child(l), y, std::move(_result));
    }
  }
  return _result;
}

LoopifyMoreTrees::tree LoopifyMoreTrees::build_bst(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of build_bst.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_build_bst {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_build_bst>;
  LoopifyMoreTrees::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = tree::leaf();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_build_bst{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_build_bst>(_popped));
      _stack.pop_back();
      _result = insert_bst(x, _result);
    }
  }
  return _result;
}

List<uint64_t> LoopifyMoreTrees::append_lists(const List<uint64_t> &l1,
                                              List<uint64_t> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = std::move(l2);
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[h, t] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      auto _cell = List<uint64_t>::Cons(h, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l1 = t.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyMoreTrees::flatten(const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of flatten.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_flatten {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _after_flatten>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ll});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ll_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<uint64_t>> &ll = *ll_ptr;
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(ll.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        _stack.emplace_back(_after_flatten{l});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [l] = std::move(std::get<_after_flatten>(_popped));
      _stack.pop_back();
      _result = append_lists(l, std::move(_result));
    }
  }
  return _result;
}

List<List<uint64_t>>
LoopifyMoreTrees::map_tree_to_list(const List<LoopifyMoreTrees::tree> &lt) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<LoopifyMoreTrees::tree> *cur_lt = &lt;
  while (true) {
    if (std::holds_alternative<List<LoopifyMoreTrees::tree>::Nil>(cur_lt->v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[t, rest] =
          std::get<List<LoopifyMoreTrees::tree>::Cons>(cur_lt->v());
      auto _cell = List<List<uint64_t>>::Cons(tree_to_list(t), nullptr);
      List<List<uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
      cur_lt = rest.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<LoopifyMoreTrees::tree>
LoopifyMoreTrees::tree_children(const LoopifyMoreTrees::tree &t) {
  if (std::holds_alternative<LoopifyMoreTrees::tree::Leaf>(t.v())) {
    return List<LoopifyMoreTrees::tree>::nil();
  } else {
    const auto &[l, _, r] = std::get<LoopifyMoreTrees::tree::Node>(t.v());
    return List<LoopifyMoreTrees::tree>::cons(
        *l, List<LoopifyMoreTrees::tree>::cons(
                *r, List<LoopifyMoreTrees::tree>::nil()));
  }
}

List<LoopifyMoreTrees::tree>
LoopifyMoreTrees::append_trees(const List<LoopifyMoreTrees::tree> &l1,
                               List<LoopifyMoreTrees::tree> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<LoopifyMoreTrees::tree>> _root{};
  std::shared_ptr<List<LoopifyMoreTrees::tree>> *_write = nullptr;
  const List<LoopifyMoreTrees::tree> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<LoopifyMoreTrees::tree>::Nil>(cur_l1->v())) {
      auto _value = std::move(l2);
      (_write ? *(*_write = std::make_shared<List<LoopifyMoreTrees::tree>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[h, t] =
          std::get<List<LoopifyMoreTrees::tree>::Cons>(cur_l1->v());
      auto _cell = List<LoopifyMoreTrees::tree>::Cons(h, nullptr);
      List<LoopifyMoreTrees::tree> &_node =
          _write ? *(*_write = std::make_shared<List<LoopifyMoreTrees::tree>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<LoopifyMoreTrees::tree>::Cons>(_node.v_mut()).l;
      cur_l1 = t.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<LoopifyMoreTrees::tree>
LoopifyMoreTrees::concat_map_children(const List<LoopifyMoreTrees::tree> &lt) {
  // Explicit stack for the non-tail recursion of concat_map_children.
  struct _call {
    const List<LoopifyMoreTrees::tree> *lt;
  };

  struct _after_concat_map_children {
    LoopifyMoreTrees::tree t;
  };

  using _frame = std::variant<_call, _after_concat_map_children>;
  List<LoopifyMoreTrees::tree> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&lt});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [lt_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<LoopifyMoreTrees::tree> &lt = *lt_ptr;
      if (std::holds_alternative<List<LoopifyMoreTrees::tree>::Nil>(lt.v())) {
        _result = List<LoopifyMoreTrees::tree>::nil();
      } else {
        const auto &[t, rest] =
            std::get<List<LoopifyMoreTrees::tree>::Cons>(lt.v());
        _stack.emplace_back(_after_concat_map_children{t});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [t] = std::move(std::get<_after_concat_map_children>(_popped));
      _stack.pop_back();
      _result = append_trees(tree_children(t), std::move(_result));
    }
  }
  return _result;
}

List<List<uint64_t>>
LoopifyMoreTrees::tree_levels_fuel(uint64_t fuel,
                                   const List<LoopifyMoreTrees::tree> &level) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  List<LoopifyMoreTrees::tree> cur_level = level;
  while (true) {
    if (fuel == 0) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<LoopifyMoreTrees::tree>::Nil>(cur_level.v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      List<uint64_t> values = flatten(map_tree_to_list(cur_level));
      List<LoopifyMoreTrees::tree> next = concat_map_children(cur_level);
      auto _cell = List<List<uint64_t>>::Cons(std::move(values), nullptr);
      List<List<uint64_t>> &_node =
          _write ? *(*_write = std::make_shared<List<List<uint64_t>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
      cur_level = std::move(next);
      fuel = fuel_;
      continue;
    }
  }
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifyMoreTrees::tree_levels(const LoopifyMoreTrees::tree &t) {
  return tree_levels_fuel(100, List<LoopifyMoreTrees::tree>::cons(
                                   t, List<LoopifyMoreTrees::tree>::nil()));
}
