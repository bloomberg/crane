#include "loopify_trees.h"

uint64_t LoopifyTrees::tree_sum(const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_tree_sum {
    uint64_t x;
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_tree_sum {
    uint64_t x;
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
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        _stack.emplace_back(_after_first_tree_sum{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_sum>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_tree_sum>(_popped).r;
      auto [x, _] = std::move(std::get<_after_first_tree_sum>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tree_sum{x, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, tree_sum_l] =
          std::move(std::get<_after_second_tree_sum>(_popped));
      _stack.pop_back();
      _result = x + (tree_sum_l + _result);
    }
  }
  return _result;
}

uint64_t LoopifyTrees::leaf_sum(const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_leaf_sum {
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_leaf_sum {
    uint64_t leaf_sum_l;
  };

  struct _after_first_leaf_sum_in_Node {
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_leaf_sum_in_Node {
    uint64_t leaf_sum_l;
  };

  using _frame = std::variant<
      _call, _after_first_leaf_sum, _after_second_leaf_sum,
      _after_first_leaf_sum_in_Node, _after_second_leaf_sum_in_Node>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(l->v())) {
          if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(r->v())) {
            _result = std::move(x);
          } else {
            _stack.emplace_back(_after_first_leaf_sum{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else {
          _stack.emplace_back(_after_first_leaf_sum_in_Node{r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_leaf_sum>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_leaf_sum>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_leaf_sum{_result});
      _stack.emplace_back(_call{&r});
    } else if (std::holds_alternative<_after_second_leaf_sum>(_popped)) {
      auto [leaf_sum_l] = std::move(std::get<_after_second_leaf_sum>(_popped));
      _stack.pop_back();
      _result = leaf_sum_l + _result;
    } else if (std::holds_alternative<_after_first_leaf_sum_in_Node>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_leaf_sum_in_Node>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_leaf_sum_in_Node{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [leaf_sum_l] =
          std::move(std::get<_after_second_leaf_sum_in_Node>(_popped));
      _stack.pop_back();
      _result = leaf_sum_l + _result;
    }
  }
  return _result;
}

LoopifyTrees::tree<uint64_t>
LoopifyTrees::insert_bst(uint64_t x, const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_insert_bst {
    uint64_t y;
    std::shared_ptr<LoopifyTrees::tree<uint64_t>> r;
  };

  struct _after_insert_bst_in_false {
    std::shared_ptr<LoopifyTrees::tree<uint64_t>> l;
    uint64_t y;
  };

  using _frame =
      std::variant<_call, _after_insert_bst, _after_insert_bst_in_false>;
  LoopifyTrees::tree<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = tree<uint64_t>::node(tree<uint64_t>::leaf(), x,
                                       tree<uint64_t>::leaf());
      } else {
        const auto &[l, y, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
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
      _result =
          tree<uint64_t>::node(std::move(_result), y, crane::shared_child(r));
    } else {
      auto [l, y] = std::move(std::get<_after_insert_bst_in_false>(_popped));
      _stack.pop_back();
      _result =
          tree<uint64_t>::node(crane::shared_child(l), y, std::move(_result));
    }
  }
  return _result;
}

uint64_t LoopifyTrees::count_paths(const LoopifyTrees::tree<uint64_t> &t,
                                   uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_count_paths {
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_count_paths {
    uint64_t count_paths_result;
  };

  struct _after_first_count_paths_in_false {
    const LoopifyTrees::tree<uint64_t> *r;
    uint64_t remaining;
  };

  struct _after_second_count_paths_in_false {
    uint64_t count_paths_result;
  };

  using _frame = std::variant<
      _call, _after_first_count_paths, _after_second_count_paths,
      _after_first_count_paths_in_false, _after_second_count_paths_in_false>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      auto [n, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        if (n == UINT64_C(0)) {
          _result = 1;
        } else {
          _result = 0;
        }
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        if (n <= x) {
          if (n == x) {
            _stack.emplace_back(_after_first_count_paths{r.get()});
            _stack.emplace_back(_call{UINT64_C(0), l.get()});
          } else {
            _result = 0;
          }
        } else {
          uint64_t remaining = crane::saturating_sub<uint64_t>(n, x);
          _stack.emplace_back(
              _after_first_count_paths_in_false{r.get(), remaining});
          _stack.emplace_back(_call{remaining, l.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_count_paths>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_count_paths>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_count_paths{_result});
      _stack.emplace_back(_call{UINT64_C(0), &r});
    } else if (std::holds_alternative<_after_second_count_paths>(_popped)) {
      auto [count_paths_result] =
          std::move(std::get<_after_second_count_paths>(_popped));
      _stack.pop_back();
      _result = count_paths_result + _result;
    } else if (std::holds_alternative<_after_first_count_paths_in_false>(
                   _popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_count_paths_in_false>(_popped).r;
      auto [_, remaining] =
          std::move(std::get<_after_first_count_paths_in_false>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_count_paths_in_false{_result});
      _stack.emplace_back(_call{remaining, &r});
    } else {
      auto [count_paths_result] =
          std::move(std::get<_after_second_count_paths_in_false>(_popped));
      _stack.pop_back();
      _result = count_paths_result + _result;
    }
  }
  return _result;
}

uint64_t
LoopifyTrees::sum_of_max_branches(const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_sum_of_max_branches {
    uint64_t x;
    const LoopifyTrees::tree<uint64_t> *r;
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
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        _stack.emplace_back(_after_first_sum_of_max_branches{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (
            std::holds_alternative<_after_first_sum_of_max_branches>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_sum_of_max_branches>(_popped).r;
      auto [x, _] =
          std::move(std::get<_after_first_sum_of_max_branches>(_popped));
      _stack.pop_back();
      uint64_t lsum = _result;
      _stack.emplace_back(_after_second_sum_of_max_branches{x, lsum});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, lsum] =
          std::move(std::get<_after_second_sum_of_max_branches>(_popped));
      _stack.pop_back();
      _result = x + (lsum <= _result ? _result : lsum);
    }
  }
  return _result;
}

uint64_t LoopifyTrees::sum_rose_list_fuel(uint64_t fuel,
                                          const List<LoopifyTrees::rose> &cs) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyTrees::rose> *cs;
    uint64_t fuel;
  };

  struct _after_first_sum_rose_list_fuel {
    uint64_t f;
    const List<LoopifyTrees::rose> *rest;
    uint64_t x;
  };

  struct _after_second_sum_rose_list_fuel {
    uint64_t x;
    uint64_t sum_rose_list_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_sum_rose_list_fuel,
                              _after_second_sum_rose_list_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&cs, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyTrees::rose> &cs = *std::get<_call>(_popped).cs;
      auto [_, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<LoopifyTrees::rose>::Nil>(cs.v())) {
          _result = 0;
        } else {
          const auto &[c, rest] =
              std::get<List<LoopifyTrees::rose>::Cons>(cs.v());
          const auto &[x, children] =
              std::get<LoopifyTrees::rose::RNode>(c.v());
          _stack.emplace_back(_after_first_sum_rose_list_fuel{f, rest.get(),
                                                              x});
          _stack.emplace_back(_call{children.get(), f});
        }
      }
    } else if (std::holds_alternative<_after_first_sum_rose_list_fuel>(_popped)) {
      const List<LoopifyTrees::rose> &rest =
          *std::get<_after_first_sum_rose_list_fuel>(_popped).rest;
      auto [f, _, x] =
          std::move(std::get<_after_first_sum_rose_list_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_rose_list_fuel{x, _result});
      _stack.emplace_back(_call{&rest, f});
    } else {
      auto [x, sum_rose_list_fuel_result] =
          std::move(std::get<_after_second_sum_rose_list_fuel>(_popped));
      _stack.pop_back();
      _result = x + (sum_rose_list_fuel_result + _result);
    }
  }
  return _result;
}

List<uint64_t>
LoopifyTrees::flatten_rose_list_fuel(uint64_t fuel,
                                     const List<LoopifyTrees::rose> &cs) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyTrees::rose> *cs;
    uint64_t fuel;
  };

  struct _after_first_flatten_rose_list_fuel {
    uint64_t f;
    const List<LoopifyTrees::rose> *rest;
    uint64_t x;
  };

  struct _after_second_flatten_rose_list_fuel {
    uint64_t x;
    List<uint64_t> flatten_rose_list_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_flatten_rose_list_fuel,
                              _after_second_flatten_rose_list_fuel>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&cs, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyTrees::rose> &cs = *std::get<_call>(_popped).cs;
      auto [_, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<LoopifyTrees::rose>::Nil>(cs.v())) {
          _result = List<uint64_t>::nil();
        } else {
          const auto &[c, rest] =
              std::get<List<LoopifyTrees::rose>::Cons>(cs.v());
          const auto &[x, children] =
              std::get<LoopifyTrees::rose::RNode>(c.v());
          _stack.emplace_back(
              _after_first_flatten_rose_list_fuel{f, rest.get(), x});
          _stack.emplace_back(_call{children.get(), f});
        }
      }
    } else if (std::holds_alternative<_after_first_flatten_rose_list_fuel>(
                   _popped)) {
      const List<LoopifyTrees::rose> &rest =
          *std::get<_after_first_flatten_rose_list_fuel>(_popped).rest;
      auto [f, _, x] =
          std::move(std::get<_after_first_flatten_rose_list_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_flatten_rose_list_fuel{x, std::move(_result)});
      _stack.emplace_back(_call{&rest, f});
    } else {
      auto [x, flatten_rose_list_fuel_result] =
          std::move(std::get<_after_second_flatten_rose_list_fuel>(_popped));
      _stack.pop_back();
      _result = List<uint64_t>::cons(
          x, flatten_rose_list_fuel_result.app(std::move(_result)));
    }
  }
  return _result;
}

uint64_t
LoopifyTrees::depth_rose_list_fuel(uint64_t fuel,
                                   const List<LoopifyTrees::rose> &cs) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyTrees::rose> *cs;
    uint64_t fuel;
  };

  struct _after_first_depth_rose_list_fuel {
    uint64_t f;
    const List<LoopifyTrees::rose> *rest;
  };

  struct _after_second_depth_rose_list_fuel {
    uint64_t d;
  };

  using _frame = std::variant<_call, _after_first_depth_rose_list_fuel,
                              _after_second_depth_rose_list_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&cs, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyTrees::rose> &cs = *std::get<_call>(_popped).cs;
      auto [_, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<LoopifyTrees::rose>::Nil>(cs.v())) {
          _result = 0;
        } else {
          const auto &[c, rest] =
              std::get<List<LoopifyTrees::rose>::Cons>(cs.v());
          const auto &[_, children] =
              std::get<LoopifyTrees::rose::RNode>(c.v());
          _stack.emplace_back(_after_first_depth_rose_list_fuel{f, rest.get()});
          _stack.emplace_back(_call{children.get(), f});
        }
      }
    } else if (
            std::holds_alternative<_after_first_depth_rose_list_fuel>(_popped)) {
      const List<LoopifyTrees::rose> &rest =
          *std::get<_after_first_depth_rose_list_fuel>(_popped).rest;
      auto [f, _] =
          std::move(std::get<_after_first_depth_rose_list_fuel>(_popped));
      _stack.pop_back();
      uint64_t d = _result + 1;
      _stack.emplace_back(_after_second_depth_rose_list_fuel{d});
      _stack.emplace_back(_call{&rest, f});
    } else {
      auto [d] =
          std::move(std::get<_after_second_depth_rose_list_fuel>(_popped));
      _stack.pop_back();
      uint64_t rest_max = _result;
      if (d <= rest_max) {
        _result = rest_max;
      } else {
        _result = d;
      }
    }
  }
  return _result;
}

LoopifyTrees::tree<uint64_t>
LoopifyTrees::tree_max(const LoopifyTrees::tree<uint64_t> &t1,
                       const LoopifyTrees::tree<uint64_t> &t2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t2;
    const LoopifyTrees::tree<uint64_t> *t1;
  };

  struct _after_first_tree_max {
    const LoopifyTrees::tree<uint64_t> *r1;
    const LoopifyTrees::tree<uint64_t> *r2;
    uint64_t max_val;
  };

  struct _after_second_tree_max {
    uint64_t max_val;
    LoopifyTrees::tree<uint64_t> tree_max_result;
  };

  using _frame =
      std::variant<_call, _after_first_tree_max, _after_second_tree_max>;
  LoopifyTrees::tree<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t2 = *std::get<_call>(_popped).t2;
      const LoopifyTrees::tree<uint64_t> &t1 = *std::get<_call>(_popped).t1;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t1.v())) {
        if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t2.v())) {
          _result = tree<uint64_t>::leaf();
        } else {
          _result = std::move(t2);
        }
      } else {
        const auto &[l1, x, r1] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t1.v());
        if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t2.v())) {
          _result = std::move(t1);
        } else {
          const auto &[l2, y, r2] =
              std::get<LoopifyTrees::tree<uint64_t>::Node>(t2.v());
          uint64_t max_val;
          if (x <= y) {
            max_val = y;
          } else {
            max_val = x;
          }
          _stack.emplace_back(
              _after_first_tree_max{r1.get(), r2.get(), max_val});
          _stack.emplace_back(_call{l2.get(), l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_tree_max>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r1 =
          *std::get<_after_first_tree_max>(_popped).r1;
      const LoopifyTrees::tree<uint64_t> &r2 =
          *std::get<_after_first_tree_max>(_popped).r2;
      auto [_, _, max_val] =
          std::move(std::get<_after_first_tree_max>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tree_max{max_val, std::move(_result)});
      _stack.emplace_back(_call{&r2, &r1});
    } else {
      auto [max_val, tree_max_result] =
          std::move(std::get<_after_second_tree_max>(_popped));
      _stack.pop_back();
      _result = tree<uint64_t>::node(std::move(tree_max_result), max_val,
                                     std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyTrees::extract_tree_values(
    const List<LoopifyTrees::tree<uint64_t>> &ts) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<LoopifyTrees::tree<uint64_t>> *cur_ts = &ts;
  while (const auto *c = std::get_if<List<LoopifyTrees::tree<uint64_t>>::Cons>(
             &cur_ts->v())) {
    const auto &[t, rest] = *c;
    if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
      cur_ts = rest.get();
    } else {
      const auto &[_, x, _] =
          std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_ts = rest.get();
    }
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<LoopifyTrees::tree<uint64_t>> LoopifyTrees::extract_tree_children(
    const List<LoopifyTrees::tree<uint64_t>> &ts) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<LoopifyTrees::tree<uint64_t>>> _root{};
  std::shared_ptr<List<LoopifyTrees::tree<uint64_t>>> *_write = nullptr;
  const List<LoopifyTrees::tree<uint64_t>> *cur_ts = &ts;
  while (const auto *c = std::get_if<List<LoopifyTrees::tree<uint64_t>>::Cons>(
             &cur_ts->v())) {
    const auto &[t, rest] = *c;
    if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
      cur_ts = rest.get();
    } else {
      const auto &[l, _, r] =
          std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
      auto _cell = List<LoopifyTrees::tree<uint64_t>>::Cons(
          *l, std::make_shared<List<LoopifyTrees::tree<uint64_t>>>(
                  List<LoopifyTrees::tree<uint64_t>>::Cons(*r, nullptr)));
      List<LoopifyTrees::tree<uint64_t>> &_node = _write
          ? *(*_write = std::make_shared<List<LoopifyTrees::tree<uint64_t>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<List<LoopifyTrees::tree<uint64_t>>::Cons>(
              std::get<List<LoopifyTrees::tree<uint64_t>>::Cons>(_node.v_mut())
                  .l->v_mut())
              .l;
      cur_ts = rest.get();
    }
  }
  auto _value = List<LoopifyTrees::tree<uint64_t>>::nil();
  (_write ? *(*_write = std::make_shared<List<LoopifyTrees::tree<uint64_t>>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<List<uint64_t>> LoopifyTrees::tree_levels_fuel(
    uint64_t fuel, const List<LoopifyTrees::tree<uint64_t>> &trees) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  List<LoopifyTrees::tree<uint64_t>> cur_trees = trees;
  while (true) {
    if (fuel == 0) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    List<uint64_t> values = extract_tree_values(cur_trees);
    if (std::holds_alternative<List<uint64_t>::Nil>(values.v())) {
      auto _value = List<List<uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<List<uint64_t>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    List<LoopifyTrees::tree<uint64_t>> children =
        extract_tree_children(cur_trees);
    auto _cell = List<List<uint64_t>>::Cons(values, nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_trees = std::move(children);
    fuel = f;
  }
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifyTrees::tree_levels(const LoopifyTrees::tree<uint64_t> &t) {
  return tree_levels_fuel(100,
                          List<LoopifyTrees::tree<uint64_t>>::cons(
                              t, List<LoopifyTrees::tree<uint64_t>>::nil()));
}

std::pair<uint64_t, uint64_t>
LoopifyTrees::count_nodes(const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_count_nodes {
    uint64_t x;
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_count_nodes {
    uint64_t x;
    uint64_t lc;
    uint64_t ls;
  };

  using _frame =
      std::variant<_call, _after_first_count_nodes, _after_second_count_nodes>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        _stack.emplace_back(_after_first_count_nodes{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_count_nodes>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_count_nodes>(_popped).r;
      auto [x, _] = std::move(std::get<_after_first_count_nodes>(_popped));
      _stack.pop_back();
      auto [lc, ls] = std::move(_result);
      _stack.emplace_back(_after_second_count_nodes{x, lc, ls});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, lc, ls] =
          std::move(std::get<_after_second_count_nodes>(_popped));
      _stack.pop_back();
      auto [rc, rs] = std::move(_result);
      _result = std::make_pair(lc + rc + 1, x + (ls + rs));
    }
  }
  return _result;
}

List<List<uint64_t>>
LoopifyTrees::append_list_lists(const List<List<uint64_t>> &l1,
                                List<List<uint64_t>> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<List<uint64_t>> *cur_l1 = &l1;
  while (const auto *c =
             std::get_if<List<List<uint64_t>>::Cons>(&cur_l1->v())) {
    const auto &[x, xs] = *c;
    auto _cell = List<List<uint64_t>>::Cons(x, nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l1 = xs.get();
  }
  auto _value = std::move(l2);
  (_write ? *(*_write =
                  std::make_shared<List<List<uint64_t>>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifyTrees::map_cons_to_all(uint64_t x, const List<List<uint64_t>> &lsts) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<List<uint64_t>> *cur_lsts = &lsts;
  while (const auto *c =
             std::get_if<List<List<uint64_t>>::Cons>(&cur_lsts->v())) {
    const auto &[p, ps] = *c;
    auto _cell =
        List<List<uint64_t>>::Cons(List<uint64_t>::cons(x, p), nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_lsts = ps.get();
  }
  auto _value = List<List<uint64_t>>::nil();
  (_write ? *(*_write =
                  std::make_shared<List<List<uint64_t>>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<List<uint64_t>>
LoopifyTrees::paths(const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_paths {
    uint64_t x;
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_paths {
    uint64_t x;
    List<List<uint64_t>> paths_l;
  };

  using _frame = std::variant<_call, _after_first_paths, _after_second_paths>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                             List<List<uint64_t>>::nil());
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        _stack.emplace_back(_after_first_paths{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_paths>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_paths>(_popped).r;
      auto [x, _] = std::move(std::get<_after_first_paths>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_paths{x, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, paths_l] = std::move(std::get<_after_second_paths>(_popped));
      _stack.pop_back();
      _result = append_list_lists(map_cons_to_all(x, paths_l),
                                  map_cons_to_all(x, _result));
    }
  }
  return _result;
}

List<uint64_t>
LoopifyTrees::collect_unsorted(const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_collect_unsorted {
    uint64_t x;
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_collect_unsorted {
    uint64_t x;
    List<uint64_t> collect_unsorted_l;
  };

  using _frame = std::variant<_call, _after_first_collect_unsorted,
                              _after_second_collect_unsorted>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        _stack.emplace_back(_after_first_collect_unsorted{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_collect_unsorted>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_collect_unsorted>(_popped).r;
      auto [x, _] = std::move(std::get<_after_first_collect_unsorted>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_collect_unsorted{x,
                                                         std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, collect_unsorted_l] =
          std::move(std::get<_after_second_collect_unsorted>(_popped));
      _stack.pop_back();
      _result =
          collect_unsorted_l.app(List<uint64_t>::cons(x, std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> LoopifyTrees::insert_sorted(uint64_t x,
                                           const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (x <= y) {
      auto _value = List<uint64_t>::cons(
          x, List<uint64_t>::cons(y, crane::shared_child(ys)));
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    auto _cell = List<uint64_t>::Cons(y, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = ys.get();
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyTrees::sort_list(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_sort_list {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sort_list>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_sort_list{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sort_list>(_popped));
      _stack.pop_back();
      _result = insert_sorted(x, _result);
    }
  }
  return _result;
}

List<uint64_t>
LoopifyTrees::collect_sorted(const LoopifyTrees::tree<uint64_t> &t) {
  return sort_list(collect_unsorted(t));
}

uint64_t LoopifyTrees::max4_impl(uint64_t a, uint64_t b, uint64_t c,
                                 uint64_t d) {
  if ((a <= b ? b : a) <= (c <= d ? d : c)) {
    if (c <= d) {
      return d;
    }
    return c;
  }
  if (a <= b) {
    return b;
  }
  return a;
}

uint64_t LoopifyTrees::min3(uint64_t a, uint64_t b, uint64_t c) {
  if (a <= b) {
    if (a <= c) {
      return a;
    }
    return c;
  }
  if (b <= c) {
    return b;
  }
  return c;
}

uint64_t LoopifyTrees::max3(uint64_t a, uint64_t b, uint64_t c) {
  if (b <= a) {
    if (c <= a) {
      return a;
    }
    return c;
  }
  if (c <= b) {
    return b;
  }
  return c;
}

std::pair<uint64_t, uint64_t>
LoopifyTrees::tree_min_max(const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_tree_min_max {
    uint64_t x;
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_tree_min_max {
    uint64_t x;
    uint64_t lmin;
    uint64_t lmax;
  };

  using _frame = std::variant<_call, _after_first_tree_min_max,
                              _after_second_tree_min_max>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        _stack.emplace_back(_after_first_tree_min_max{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_min_max>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_tree_min_max>(_popped).r;
      auto [x, _] = std::move(std::get<_after_first_tree_min_max>(_popped));
      _stack.pop_back();
      auto [lmin, lmax] = std::move(_result);
      _stack.emplace_back(_after_second_tree_min_max{x, lmin, lmax});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, lmin, lmax] =
          std::move(std::get<_after_second_tree_min_max>(_popped));
      _stack.pop_back();
      auto [rmin, rmax] = std::move(_result);
      _result = std::make_pair(
          min3(lmin == UINT64_C(0) ? x : lmin, rmin == 0 ? x : rmin, x),
          max3(lmax, rmax, x));
    }
  }
  return _result;
}

uint64_t LoopifyTrees::all_paths_sum(const LoopifyTrees::tree<uint64_t> &t) {
  uint64_t acc = 0;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *tree0;
    uint64_t acc;
  };

  struct _after_first_sum_with_acc {
    const LoopifyTrees::tree<uint64_t> *r;
    uint64_t new_acc;
  };

  struct _after_second_sum_with_acc {
    uint64_t sum_with_acc_result;
  };

  using _frame = std::variant<_call, _after_first_sum_with_acc,
                              _after_second_sum_with_acc>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t, acc});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).tree0;
      auto [_, acc] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = acc;
      } else {
        const auto &[l, x, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        uint64_t new_acc = acc + x;
        _stack.emplace_back(_after_first_sum_with_acc{r.get(), new_acc});
        _stack.emplace_back(_call{l.get(), new_acc});
      }
    } else if (std::holds_alternative<_after_first_sum_with_acc>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_sum_with_acc>(_popped).r;
      auto [_, new_acc] =
          std::move(std::get<_after_first_sum_with_acc>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_with_acc{_result});
      _stack.emplace_back(_call{&r, new_acc});
    } else {
      auto [sum_with_acc_result] =
          std::move(std::get<_after_second_sum_with_acc>(_popped));
      _stack.pop_back();
      _result = sum_with_acc_result + _result;
    }
  }
  return _result;
}

bool LoopifyTrees::tree_contains(uint64_t x,
                                 const LoopifyTrees::tree<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyTrees::tree<uint64_t> *t;
  };

  struct _after_first_tree_contains {
    uint64_t v;
    const LoopifyTrees::tree<uint64_t> *r;
  };

  struct _after_second_tree_contains {
    uint64_t v;
    bool tree_contains_result;
  };

  using _frame = std::variant<_call, _after_first_tree_contains,
                              _after_second_tree_contains>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyTrees::tree<uint64_t>::Leaf>(t.v())) {
        _result = false;
      } else {
        const auto &[l, v, r] =
            std::get<LoopifyTrees::tree<uint64_t>::Node>(t.v());
        _stack.emplace_back(_after_first_tree_contains{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_contains>(_popped)) {
      const LoopifyTrees::tree<uint64_t> &r =
          *std::get<_after_first_tree_contains>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_tree_contains>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tree_contains{v, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, tree_contains_result] =
          std::move(std::get<_after_second_tree_contains>(_popped));
      _stack.pop_back();
      _result = x == v || tree_contains_result || _result;
    }
  }
  return _result;
}
