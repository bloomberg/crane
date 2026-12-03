#include "mem_safety_probe28.h"

uint64_t MemSafetyProbe28::tree_sum(const MemSafetyProbe28::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe28::tree *t;
  };

  struct _after_first_tree_sum {
    uint64_t v;
    const MemSafetyProbe28::tree *r;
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
      const MemSafetyProbe28::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe28::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_sum{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_sum>(_popped)) {
      const MemSafetyProbe28::tree &r =
          *std::get<_after_first_tree_sum>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_tree_sum>(_popped));
      _stack.pop_back();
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

uint64_t MemSafetyProbe28::tree_depth(const MemSafetyProbe28::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe28::tree *t;
  };

  struct _after_first_tree_depth {
    const MemSafetyProbe28::tree *r;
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
      const MemSafetyProbe28::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] = std::get<MemSafetyProbe28::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_depth{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_depth>(_popped)) {
      const MemSafetyProbe28::tree &r =
          *std::get<_after_first_tree_depth>(_popped).r;
      _stack.pop_back();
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

uint64_t MemSafetyProbe28::zip_trees(const MemSafetyProbe28::tree &t1,
                                     const MemSafetyProbe28::tree &t2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    MemSafetyProbe28::tree t2;
    const MemSafetyProbe28::tree *t1;
  };

  struct _after_first_zip_trees {
    uint64_t v1;
    const MemSafetyProbe28::tree *r1;
  };

  struct _after_second_zip_trees {
    uint64_t v1;
    uint64_t zip_trees_result;
  };

  struct _after_first_zip_trees_in_Node {
    MemSafetyProbe28::tree t2;
    uint64_t v1;
    const MemSafetyProbe28::tree *r1;
    uint64_t v2;
    std::shared_ptr<MemSafetyProbe28::tree> r2;
  };

  struct _after_second_zip_trees_in_Node {
    MemSafetyProbe28::tree t2;
    uint64_t v1;
    uint64_t v2;
    uint64_t zip_trees_result;
  };

  using _frame = std::variant<
      _call, _after_first_zip_trees, _after_second_zip_trees,
      _after_first_zip_trees_in_Node, _after_second_zip_trees_in_Node>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe28::tree &t1 = *std::get<_call>(_popped).t1;
      auto [t2, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t1.v())) {
        _result = tree_sum(t2);
      } else {
        const auto &[l1, v1, r1] =
            std::get<MemSafetyProbe28::tree::Node>(t1.v());
        if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t2.v())) {
          _stack.emplace_back(_after_first_zip_trees{v1, r1.get()});
          _stack.emplace_back(_call{tree::leaf(), l1.get()});
        } else {
          const auto &[l2, v2, r2] =
              std::get<MemSafetyProbe28::tree::Node>(t2.v());
          _stack.emplace_back(
              _after_first_zip_trees_in_Node{t2, v1, r1.get(), v2, r2});
          _stack.emplace_back(_call{*l2, l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_zip_trees>(_popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_zip_trees>(_popped).r1;
      auto [v1, _] = std::move(std::get<_after_first_zip_trees>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_zip_trees{v1, _result});
      _stack.emplace_back(_call{tree::leaf(), &r1});
    } else if (std::holds_alternative<_after_second_zip_trees>(_popped)) {
      auto [v1, zip_trees_result] =
          std::move(std::get<_after_second_zip_trees>(_popped));
      _stack.pop_back();
      _result = v1 + zip_trees_result + _result;
    } else if (std::holds_alternative<_after_first_zip_trees_in_Node>(_popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_zip_trees_in_Node>(_popped).r1;
      auto [t2, v1, _, v2, r2] =
          std::move(std::get<_after_first_zip_trees_in_Node>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_zip_trees_in_Node{std::move(t2), v1, v2, _result});
      _stack.emplace_back(_call{*r2, &r1});
    } else {
      auto [t2, v1, v2, zip_trees_result] =
          std::move(std::get<_after_second_zip_trees_in_Node>(_popped));
      _stack.pop_back();
      _result = zip_trees_result + v1 + v2 + _result + tree_sum(t2);
    }
  }
  return _result;
}

uint64_t MemSafetyProbe28::zip_depth(const MemSafetyProbe28::tree &t1,
                                     const MemSafetyProbe28::tree &t2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    MemSafetyProbe28::tree t2;
    const MemSafetyProbe28::tree *t1;
  };

  struct _after_first_zip_depth {
    uint64_t v1;
    const MemSafetyProbe28::tree *r1;
  };

  struct _after_second_zip_depth {
    uint64_t v1;
    uint64_t zip_depth_result;
  };

  struct _after_first_zip_depth_in_Node {
    MemSafetyProbe28::tree t2;
    const MemSafetyProbe28::tree *r1;
    std::shared_ptr<MemSafetyProbe28::tree> r2;
  };

  struct _after_second_zip_depth_in_Node {
    MemSafetyProbe28::tree t2;
    uint64_t zip_depth_result;
  };

  using _frame = std::variant<
      _call, _after_first_zip_depth, _after_second_zip_depth,
      _after_first_zip_depth_in_Node, _after_second_zip_depth_in_Node>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe28::tree &t1 = *std::get<_call>(_popped).t1;
      auto [t2, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t1.v())) {
        _result = tree_depth(t2);
      } else {
        const auto &[l1, v1, r1] =
            std::get<MemSafetyProbe28::tree::Node>(t1.v());
        if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t2.v())) {
          _stack.emplace_back(_after_first_zip_depth{v1, r1.get()});
          _stack.emplace_back(_call{tree::leaf(), l1.get()});
        } else {
          const auto &[l2, _, r2] =
              std::get<MemSafetyProbe28::tree::Node>(t2.v());
          _stack.emplace_back(_after_first_zip_depth_in_Node{t2, r1.get(), r2});
          _stack.emplace_back(_call{*l2, l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_zip_depth>(_popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_zip_depth>(_popped).r1;
      auto [v1, _] = std::move(std::get<_after_first_zip_depth>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_zip_depth{v1, _result});
      _stack.emplace_back(_call{tree::leaf(), &r1});
    } else if (std::holds_alternative<_after_second_zip_depth>(_popped)) {
      auto [v1, zip_depth_result] =
          std::move(std::get<_after_second_zip_depth>(_popped));
      _stack.pop_back();
      _result = v1 + zip_depth_result + _result;
    } else if (std::holds_alternative<_after_first_zip_depth_in_Node>(_popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_zip_depth_in_Node>(_popped).r1;
      auto [t2, _, r2] =
          std::move(std::get<_after_first_zip_depth_in_Node>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_zip_depth_in_Node{std::move(t2), _result});
      _stack.emplace_back(_call{*r2, &r1});
    } else {
      auto [t2, zip_depth_result] =
          std::move(std::get<_after_second_zip_depth_in_Node>(_popped));
      _stack.pop_back();
      _result = zip_depth_result + tree_depth(t2) + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe28::zip_and_sum(const MemSafetyProbe28::tree &t1,
                                       const MemSafetyProbe28::tree &t2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    MemSafetyProbe28::tree t2;
    const MemSafetyProbe28::tree *t1;
  };

  struct _after_first_zip_and_sum {
    uint64_t v1;
    const MemSafetyProbe28::tree *r1;
  };

  struct _after_second_zip_and_sum {
    uint64_t v1;
    uint64_t zip_and_sum_result;
  };

  struct _after_first_zip_and_sum_in_Node {
    const MemSafetyProbe28::tree *r1;
    std::shared_ptr<MemSafetyProbe28::tree> l2;
    uint64_t v2;
    std::shared_ptr<MemSafetyProbe28::tree> r2;
  };

  struct _after_second_zip_and_sum_in_Node {
    std::shared_ptr<MemSafetyProbe28::tree> l2;
    uint64_t v2;
    std::shared_ptr<MemSafetyProbe28::tree> r2;
    uint64_t zip_and_sum_result;
  };

  using _frame = std::variant<
      _call, _after_first_zip_and_sum, _after_second_zip_and_sum,
      _after_first_zip_and_sum_in_Node, _after_second_zip_and_sum_in_Node>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe28::tree &t1 = *std::get<_call>(_popped).t1;
      auto [t2, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t1.v())) {
        _result = tree_sum(t2);
      } else {
        const auto &[l1, v1, r1] =
            std::get<MemSafetyProbe28::tree::Node>(t1.v());
        if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t2.v())) {
          _stack.emplace_back(_after_first_zip_and_sum{v1, r1.get()});
          _stack.emplace_back(_call{tree::leaf(), l1.get()});
        } else {
          const auto &[l2, v2, r2] =
              std::get<MemSafetyProbe28::tree::Node>(t2.v());
          _stack.emplace_back(
              _after_first_zip_and_sum_in_Node{r1.get(), l2, v2, r2});
          _stack.emplace_back(_call{*l2, l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_zip_and_sum>(_popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_zip_and_sum>(_popped).r1;
      auto [v1, _] = std::move(std::get<_after_first_zip_and_sum>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_zip_and_sum{v1, _result});
      _stack.emplace_back(_call{tree::leaf(), &r1});
    } else if (std::holds_alternative<_after_second_zip_and_sum>(_popped)) {
      auto [v1, zip_and_sum_result] =
          std::move(std::get<_after_second_zip_and_sum>(_popped));
      _stack.pop_back();
      _result = zip_and_sum_result + v1 + _result;
    } else if (
                   std::holds_alternative<_after_first_zip_and_sum_in_Node>(
                       _popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_zip_and_sum_in_Node>(_popped).r1;
      auto [_, l2, v2, r2] =
          std::move(std::get<_after_first_zip_and_sum_in_Node>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_zip_and_sum_in_Node{std::move(l2), v2, r2, _result});
      _stack.emplace_back(_call{*r2, &r1});
    } else {
      auto [l2, v2, r2, zip_and_sum_result] =
          std::move(std::get<_after_second_zip_and_sum_in_Node>(_popped));
      _stack.pop_back();
      _result =
          zip_and_sum_result + v2 + _result + tree_sum(*l2) + tree_sum(*r2);
    }
  }
  return _result;
}

uint64_t MemSafetyProbe28::double_zip(const MemSafetyProbe28::tree &t1,
                                      const MemSafetyProbe28::tree &t2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe28::tree *t2;
    const MemSafetyProbe28::tree *t1;
  };

  struct _after_first_double_zip {
    const MemSafetyProbe28::tree *t2;
    uint64_t v1;
    const MemSafetyProbe28::tree *r1;
  };

  struct _after_second_double_zip {
    uint64_t v1;
    uint64_t double_zip_result;
  };

  struct _after_first_double_zip_in_Node {
    MemSafetyProbe28::tree t2;
    const MemSafetyProbe28::tree *r1;
    uint64_t v2;
    const MemSafetyProbe28::tree *r2;
  };

  struct _after_second_double_zip_in_Node {
    MemSafetyProbe28::tree t2;
    uint64_t v2;
    uint64_t double_zip_result;
  };

  using _frame = std::variant<
      _call, _after_first_double_zip, _after_second_double_zip,
      _after_first_double_zip_in_Node, _after_second_double_zip_in_Node>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe28::tree &t2 = *std::get<_call>(_popped).t2;
      const MemSafetyProbe28::tree &t1 = *std::get<_call>(_popped).t1;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t1.v())) {
        _result = tree_sum(t2);
      } else {
        const auto &[l1, v1, r1] =
            std::get<MemSafetyProbe28::tree::Node>(t1.v());
        if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t2.v())) {
          _stack.emplace_back(_after_first_double_zip{&t2, v1, r1.get()});
          _stack.emplace_back(_call{&t2, l1.get()});
        } else {
          const auto &[l2, v2, r2] =
              std::get<MemSafetyProbe28::tree::Node>(t2.v());
          _stack.emplace_back(
              _after_first_double_zip_in_Node{t2, r1.get(), v2, r2.get()});
          _stack.emplace_back(_call{l2.get(), l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_double_zip>(_popped)) {
      const MemSafetyProbe28::tree &t2 =
          *std::get<_after_first_double_zip>(_popped).t2;
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_double_zip>(_popped).r1;
      auto [_, v1, _] = std::move(std::get<_after_first_double_zip>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_double_zip{v1, _result});
      _stack.emplace_back(_call{&t2, &r1});
    } else if (std::holds_alternative<_after_second_double_zip>(_popped)) {
      auto [v1, double_zip_result] =
          std::move(std::get<_after_second_double_zip>(_popped));
      _stack.pop_back();
      _result = double_zip_result + v1 + _result;
    } else if (std::holds_alternative<_after_first_double_zip_in_Node>(_popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_double_zip_in_Node>(_popped).r1;
      const MemSafetyProbe28::tree &r2 =
          *std::get<_after_first_double_zip_in_Node>(_popped).r2;
      auto [t2, _, v2, _] =
          std::move(std::get<_after_first_double_zip_in_Node>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_double_zip_in_Node{t2, v2, _result});
      _stack.emplace_back(_call{&r2, &r1});
    } else {
      auto [t2, v2, double_zip_result] =
          std::move(std::get<_after_second_double_zip_in_Node>(_popped));
      _stack.pop_back();
      _result = double_zip_result + _result + v2 + tree_sum(t2);
    }
  }
  return _result;
}

List<uint64_t> MemSafetyProbe28::zip_collect(const MemSafetyProbe28::tree &t1,
                                             const MemSafetyProbe28::tree &t2,
                                             List<uint64_t> acc) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<uint64_t> acc;
    MemSafetyProbe28::tree t2;
    const MemSafetyProbe28::tree *t1;
  };

  struct _after_first_zip_collect {
    const MemSafetyProbe28::tree *l1;
    uint64_t v1;
  };

  struct _after_first_zip_collect_in_Node {
    const MemSafetyProbe28::tree *l1;
    uint64_t v1;
    std::shared_ptr<MemSafetyProbe28::tree> l2;
    uint64_t v2;
  };

  using _frame = std::variant<_call, _after_first_zip_collect,
                              _after_first_zip_collect_in_Node>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(acc), t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe28::tree &t1 = *std::get<_call>(_popped).t1;
      auto [acc, t2, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t1.v())) {
        _result = std::move(acc);
      } else {
        const auto &[l1, v1, r1] =
            std::get<MemSafetyProbe28::tree::Node>(t1.v());
        if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t2.v())) {
          _stack.emplace_back(_after_first_zip_collect{l1.get(), v1});
          _stack.emplace_back(_call{std::move(acc), tree::leaf(), r1.get()});
        } else {
          const auto &[l2, v2, r2] =
              std::get<MemSafetyProbe28::tree::Node>(t2.v());
          _stack.emplace_back(
              _after_first_zip_collect_in_Node{l1.get(), v1, l2, v2});
          _stack.emplace_back(_call{std::move(acc), *r2, r1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_zip_collect>(_popped)) {
      const MemSafetyProbe28::tree &l1 =
          *std::get<_after_first_zip_collect>(_popped).l1;
      auto [_, v1] = std::move(std::get<_after_first_zip_collect>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call{List<uint64_t>::cons(v1, std::move(_result)),
                                tree::leaf(), &l1});
    } else {
      const MemSafetyProbe28::tree &l1 =
          *std::get<_after_first_zip_collect_in_Node>(_popped).l1;
      auto [_, v1, l2, v2] =
          std::move(std::get<_after_first_zip_collect_in_Node>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call{
          List<uint64_t>::cons(v1,
                               List<uint64_t>::cons(v2, std::move(_result))),
          *l2, &l1});
    }
  }
  return _result;
}

uint64_t MemSafetyProbe28::list_sum(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_list_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_list_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_list_sum{x});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_list_sum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

MemSafetyProbe28::tree
MemSafetyProbe28::merge_trees(const MemSafetyProbe28::tree &t1,
                              const MemSafetyProbe28::tree &t2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    MemSafetyProbe28::tree t2;
    const MemSafetyProbe28::tree *t1;
  };

  struct _after_first_merge_trees {
    uint64_t v1;
    const MemSafetyProbe28::tree *r1;
  };

  struct _after_second_merge_trees {
    uint64_t v1;
    MemSafetyProbe28::tree merge_trees_result;
  };

  struct _after_first_merge_trees_in_Node {
    uint64_t v1;
    const MemSafetyProbe28::tree *r1;
    uint64_t v2;
    std::shared_ptr<MemSafetyProbe28::tree> r2;
  };

  struct _after_second_merge_trees_in_Node {
    uint64_t v1;
    uint64_t v2;
    MemSafetyProbe28::tree merge_trees_result;
  };

  using _frame = std::variant<
      _call, _after_first_merge_trees, _after_second_merge_trees,
      _after_first_merge_trees_in_Node, _after_second_merge_trees_in_Node>;
  MemSafetyProbe28::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe28::tree &t1 = *std::get<_call>(_popped).t1;
      auto [t2, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t1.v())) {
        _result = std::move(t2);
      } else {
        const auto &[l1, v1, r1] =
            std::get<MemSafetyProbe28::tree::Node>(t1.v());
        if (std::holds_alternative<MemSafetyProbe28::tree::Leaf>(t2.v())) {
          _stack.emplace_back(_after_first_merge_trees{v1, r1.get()});
          _stack.emplace_back(_call{tree::leaf(), l1.get()});
        } else {
          const auto &[l2, v2, r2] =
              std::get<MemSafetyProbe28::tree::Node>(t2.v());
          _stack.emplace_back(
              _after_first_merge_trees_in_Node{v1, r1.get(), v2, r2});
          _stack.emplace_back(_call{*l2, l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_merge_trees>(_popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_merge_trees>(_popped).r1;
      auto [v1, _] = std::move(std::get<_after_first_merge_trees>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_merge_trees{v1, std::move(_result)});
      _stack.emplace_back(_call{tree::leaf(), &r1});
    } else if (std::holds_alternative<_after_second_merge_trees>(_popped)) {
      auto [v1, merge_trees_result] =
          std::move(std::get<_after_second_merge_trees>(_popped));
      _stack.pop_back();
      _result =
          tree::node(std::move(merge_trees_result), v1, std::move(_result));
    } else if (
                   std::holds_alternative<_after_first_merge_trees_in_Node>(
                       _popped)) {
      const MemSafetyProbe28::tree &r1 =
          *std::get<_after_first_merge_trees_in_Node>(_popped).r1;
      auto [v1, _, v2, r2] =
          std::move(std::get<_after_first_merge_trees_in_Node>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_merge_trees_in_Node{v1, v2, std::move(_result)});
      _stack.emplace_back(_call{*r2, &r1});
    } else {
      auto [v1, v2, merge_trees_result] =
          std::move(std::get<_after_second_merge_trees_in_Node>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(merge_trees_result), v1 + v2,
                           std::move(_result));
    }
  }
  return _result;
}

MemSafetyProbe28::tree MemSafetyProbe28::build_balanced(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_first_build_balanced {
    uint64_t n;
    uint64_t n_;
  };

  struct _after_second_build_balanced {
    uint64_t n;
    MemSafetyProbe28::tree build_balanced_n_;
  };

  using _frame = std::variant<_call, _after_first_build_balanced,
                              _after_second_build_balanced>;
  MemSafetyProbe28::tree _result{};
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
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_first_build_balanced{n, n_});
        _stack.emplace_back(_call{n_});
      }
    } else if (std::holds_alternative<_after_first_build_balanced>(_popped)) {
      auto [n, n_] = std::move(std::get<_after_first_build_balanced>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_build_balanced{n, std::move(_result)});
      _stack.emplace_back(_call{n_});
    } else {
      auto [n, build_balanced_n_] =
          std::move(std::get<_after_second_build_balanced>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(build_balanced_n_), n, std::move(_result));
    }
  }
  return _result;
}
