#include "mem_safety_probe22.h"

uint64_t MemSafetyProbe22::tree_sum(const MemSafetyProbe22::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe22::tree *t;
  };

  struct _after_first_tree_sum {
    uint64_t v;
    const MemSafetyProbe22::tree *r;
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
      const MemSafetyProbe22::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_sum{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_sum>(_popped)) {
      const MemSafetyProbe22::tree &r =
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

std::pair<MemSafetyProbe22::tree, uint64_t>
MemSafetyProbe22::sum_and_rebuild(const MemSafetyProbe22::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe22::tree *t;
  };

  struct _after_first_sum_and_rebuild {
    uint64_t v;
    const MemSafetyProbe22::tree *r;
  };

  struct _after_second_sum_and_rebuild {
    uint64_t v;
    std::pair<MemSafetyProbe22::tree, uint64_t> sum_and_rebuild_l;
  };

  using _frame = std::variant<_call, _after_first_sum_and_rebuild,
                              _after_second_sum_and_rebuild>;
  std::pair<MemSafetyProbe22::tree, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe22::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
        _result = std::make_pair(tree::leaf(), UINT64_C(0));
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
        _stack.emplace_back(_after_first_sum_and_rebuild{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_sum_and_rebuild>(_popped)) {
      const MemSafetyProbe22::tree &r =
          *std::get<_after_first_sum_and_rebuild>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_sum_and_rebuild>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_and_rebuild{v, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, pl] =
          std::move(std::get<_after_second_sum_and_rebuild>(_popped));
      _stack.pop_back();
      std::pair<MemSafetyProbe22::tree, uint64_t> pr = std::move(_result);
      _result = std::make_pair(
          tree::node(std::move(pl.first), v, std::move(pr.first)),
          pl.second + v + pr.second);
    }
  }
  return _result;
}

MemSafetyProbe22::tree
MemSafetyProbe22::double_tree(const MemSafetyProbe22::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe22::tree *t;
  };

  struct _after_first_double_tree {
    uint64_t v;
    const MemSafetyProbe22::tree *r;
  };

  struct _after_second_double_tree {
    uint64_t v;
    MemSafetyProbe22::tree double_tree_l;
  };

  using _frame =
      std::variant<_call, _after_first_double_tree, _after_second_double_tree>;
  MemSafetyProbe22::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe22::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
        _result = tree::leaf();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
        _stack.emplace_back(_after_first_double_tree{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_double_tree>(_popped)) {
      const MemSafetyProbe22::tree &r =
          *std::get<_after_first_double_tree>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_double_tree>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_double_tree{v, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, double_tree_l] =
          std::move(std::get<_after_second_double_tree>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(double_tree_l), v * UINT64_C(2),
                           std::move(_result));
    }
  }
  return _result;
}

uint64_t MemSafetyProbe22::weighted_sum(const MemSafetyProbe22::tree &t,
                                        uint64_t w) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t w;
    const MemSafetyProbe22::tree *t;
  };

  struct _after_first_weighted_sum {
    uint64_t w;
    uint64_t v;
    const MemSafetyProbe22::tree *r;
  };

  struct _after_second_weighted_sum {
    uint64_t w;
    uint64_t v;
    uint64_t weighted_sum_result;
  };

  using _frame = std::variant<_call, _after_first_weighted_sum,
                              _after_second_weighted_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{w, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe22::tree &t = *std::get<_call>(_popped).t;
      auto [w, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
        _stack.emplace_back(_after_first_weighted_sum{w, v, r.get()});
        _stack.emplace_back(_call{w + UINT64_C(1), l.get()});
      }
    } else if (std::holds_alternative<_after_first_weighted_sum>(_popped)) {
      const MemSafetyProbe22::tree &r =
          *std::get<_after_first_weighted_sum>(_popped).r;
      auto [w, v, _] = std::move(std::get<_after_first_weighted_sum>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_weighted_sum{w, v, _result});
      _stack.emplace_back(_call{w + UINT64_C(1), &r});
    } else {
      auto [w, v, weighted_sum_result] =
          std::move(std::get<_after_second_weighted_sum>(_popped));
      _stack.pop_back();
      _result = weighted_sum_result + v * w + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe22::split_sum(const MemSafetyProbe22::tree &t,
                                     uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    MemSafetyProbe22::tree t;
  };

  struct _after_first_split_sum {
    uint64_t n_;
    uint64_t v;
    std::shared_ptr<MemSafetyProbe22::tree> r;
  };

  struct _after_second_split_sum {
    uint64_t split_sum_result;
  };

  using _frame =
      std::variant<_call, _after_first_split_sum, _after_second_split_sum>;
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
        if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
          _result = 0;
        } else {
          const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
          _stack.emplace_back(_after_first_split_sum{n_, v, r});
          _stack.emplace_back(_call{
              n_, tree::node(crane::shared_child(l), v + 1, tree::leaf())});
        }
      }
    } else if (std::holds_alternative<_after_first_split_sum>(_popped)) {
      auto [n_, v, r] = std::move(std::get<_after_first_split_sum>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_split_sum{_result});
      _stack.emplace_back(
          _call{n_, tree::node(tree::leaf(), v + UINT64_C(1),
                               crane::shared_child(r))});
    } else {
      auto [split_sum_result] =
          std::move(std::get<_after_second_split_sum>(_popped));
      _stack.pop_back();
      _result = split_sum_result + _result;
    }
  }
  return _result;
}

MemSafetyProbe22::tree
MemSafetyProbe22::mirror(const MemSafetyProbe22::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe22::tree *t;
  };

  struct _after_first_mirror {
    const MemSafetyProbe22::tree *l;
    uint64_t v;
  };

  struct _after_second_mirror {
    uint64_t v;
    MemSafetyProbe22::tree mirror_r;
  };

  using _frame = std::variant<_call, _after_first_mirror, _after_second_mirror>;
  MemSafetyProbe22::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe22::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
        _result = tree::leaf();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
        _stack.emplace_back(_after_first_mirror{l.get(), v});
        _stack.emplace_back(_call{r.get()});
      }
    } else if (std::holds_alternative<_after_first_mirror>(_popped)) {
      const MemSafetyProbe22::tree &l =
          *std::get<_after_first_mirror>(_popped).l;
      auto [_, v] = std::move(std::get<_after_first_mirror>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_mirror{v, std::move(_result)});
      _stack.emplace_back(_call{&l});
    } else {
      auto [v, mirror_r] = std::move(std::get<_after_second_mirror>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(mirror_r), v, std::move(_result));
    }
  }
  return _result;
}

MemSafetyProbe22::tree MemSafetyProbe22::insert(const MemSafetyProbe22::tree &t,
                                                uint64_t x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe22::tree *t;
  };

  struct _after_insert {
    uint64_t v;
    std::shared_ptr<MemSafetyProbe22::tree> r;
  };

  struct _after_insert_in_false {
    std::shared_ptr<MemSafetyProbe22::tree> l;
    uint64_t v;
  };

  using _frame = std::variant<_call, _after_insert, _after_insert_in_false>;
  MemSafetyProbe22::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe22::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
        _result = tree::node(tree::leaf(), x, tree::leaf());
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
        if (x <= v) {
          _stack.emplace_back(_after_insert{v, r});
          _stack.emplace_back(_call{l.get()});
        } else {
          _stack.emplace_back(_after_insert_in_false{l, v});
          _stack.emplace_back(_call{r.get()});
        }
      }
    } else if (std::holds_alternative<_after_insert>(_popped)) {
      auto [v, r] = std::move(std::get<_after_insert>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(_result), v, crane::shared_child(r));
    } else {
      auto [l, v] = std::move(std::get<_after_insert_in_false>(_popped));
      _stack.pop_back();
      _result = tree::node(crane::shared_child(l), v, std::move(_result));
    }
  }
  return _result;
}

MemSafetyProbe22::tree MemSafetyProbe22::insert_all(MemSafetyProbe22::tree t,
                                                    const List<uint64_t> &xs) {
  const List<uint64_t> *cur_xs = &xs;
  MemSafetyProbe22::tree cur_t = std::move(t);
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
    const auto &[x, rest] = *c;
    cur_xs = rest.get();
    cur_t = insert(cur_t, x);
  }
  return cur_t;
}

MemSafetyProbe22::tree
MemSafetyProbe22::label_depth(const MemSafetyProbe22::tree &t, uint64_t d) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t d;
    const MemSafetyProbe22::tree *t;
  };

  struct _after_first_label_depth {
    uint64_t d;
    uint64_t v;
    const MemSafetyProbe22::tree *r;
  };

  struct _after_second_label_depth {
    uint64_t d;
    uint64_t v;
    MemSafetyProbe22::tree label_depth_result;
  };

  using _frame =
      std::variant<_call, _after_first_label_depth, _after_second_label_depth>;
  MemSafetyProbe22::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{d, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe22::tree &t = *std::get<_call>(_popped).t;
      auto [d, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe22::tree::Leaf>(t.v())) {
        _result = tree::leaf();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe22::tree::Node>(t.v());
        _stack.emplace_back(_after_first_label_depth{d, v, r.get()});
        _stack.emplace_back(_call{d + UINT64_C(1), l.get()});
      }
    } else if (std::holds_alternative<_after_first_label_depth>(_popped)) {
      const MemSafetyProbe22::tree &r =
          *std::get<_after_first_label_depth>(_popped).r;
      auto [d, v, _] = std::move(std::get<_after_first_label_depth>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_label_depth{d, v, std::move(_result)});
      _stack.emplace_back(_call{d + UINT64_C(1), &r});
    } else {
      auto [d, v, label_depth_result] =
          std::move(std::get<_after_second_label_depth>(_popped));
      _stack.pop_back();
      _result =
          tree::node(std::move(label_depth_result), v + d, std::move(_result));
    }
  }
  return _result;
}
