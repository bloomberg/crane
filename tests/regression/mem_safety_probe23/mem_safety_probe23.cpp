#include "mem_safety_probe23.h"

uint64_t MemSafetyProbe23::tree_sum(const MemSafetyProbe23::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_tree_sum {
    uint64_t v;
    const MemSafetyProbe23::tree *r;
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
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_sum{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_sum>(_popped)) {
      const MemSafetyProbe23::tree &r =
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

uint64_t MemSafetyProbe23::tree_size(const MemSafetyProbe23::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_tree_size {
    const MemSafetyProbe23::tree *r;
  };

  struct _after_second_tree_size {
    uint64_t tree_size_l;
  };

  using _frame =
      std::variant<_call, _after_first_tree_size, _after_second_tree_size>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = 1;
      } else {
        const auto &[l, _, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_size{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_size>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_tree_size>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_tree_size{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [tree_size_l] =
          std::move(std::get<_after_second_tree_size>(_popped));
      _stack.pop_back();
      _result = UINT64_C(1) + tree_size_l + _result;
    }
  }
  return _result;
}

std::pair<MemSafetyProbe23::tree, uint64_t>
MemSafetyProbe23::sum_with_original(const MemSafetyProbe23::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_sum_with_original {
    MemSafetyProbe23::tree t;
    uint64_t v;
    const MemSafetyProbe23::tree *r;
  };

  struct _after_second_sum_with_original {
    MemSafetyProbe23::tree t;
    uint64_t v;
    std::pair<MemSafetyProbe23::tree, uint64_t> sum_with_original_l;
  };

  using _frame = std::variant<_call, _after_first_sum_with_original,
                              _after_second_sum_with_original>;
  std::pair<MemSafetyProbe23::tree, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = std::make_pair(tree::leaf(), UINT64_C(0));
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        _stack.emplace_back(_after_first_sum_with_original{t, v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_sum_with_original>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_sum_with_original>(_popped).r;
      auto [t, v, _] =
          std::move(std::get<_after_first_sum_with_original>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_sum_with_original{t, v, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [t, v, pl] =
          std::move(std::get<_after_second_sum_with_original>(_popped));
      _stack.pop_back();
      std::pair<MemSafetyProbe23::tree, uint64_t> pr = std::move(_result);
      _result = std::make_pair(std::move(t), pl.second + v + pr.second);
    }
  }
  return _result;
}

std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree>
MemSafetyProbe23::dup_and_double(const MemSafetyProbe23::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_dup_and_double {
    MemSafetyProbe23::tree t;
    uint64_t v;
    const MemSafetyProbe23::tree *r;
  };

  struct _after_second_dup_and_double {
    MemSafetyProbe23::tree t;
    uint64_t v;
    std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree> dup_and_double_l;
  };

  using _frame = std::variant<_call, _after_first_dup_and_double,
                              _after_second_dup_and_double>;
  std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = std::make_pair(tree::leaf(), tree::leaf());
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        _stack.emplace_back(_after_first_dup_and_double{t, v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_dup_and_double>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_dup_and_double>(_popped).r;
      auto [t, v, _] =
          std::move(std::get<_after_first_dup_and_double>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_dup_and_double{t, v, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [t, v, pl] =
          std::move(std::get<_after_second_dup_and_double>(_popped));
      _stack.pop_back();
      std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree> pr =
          std::move(_result);
      _result = std::make_pair(std::move(t),
                               tree::node(std::move(pl.second), v * UINT64_C(2),
                                          std::move(pr.second)));
    }
  }
  return _result;
}

std::pair<std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree>, uint64_t>
MemSafetyProbe23::collect_children(const MemSafetyProbe23::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_collect_children {
    std::shared_ptr<MemSafetyProbe23::tree> l;
    uint64_t v;
    const MemSafetyProbe23::tree *r;
  };

  struct _after_second_collect_children {
    std::shared_ptr<MemSafetyProbe23::tree> l;
    uint64_t v;
    const MemSafetyProbe23::tree *r;
    std::pair<std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree>,
              uint64_t> collect_children_l;
  };

  using _frame = std::variant<_call, _after_first_collect_children,
                              _after_second_collect_children>;
  std::pair<std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree>,
            uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = std::make_pair(std::make_pair(tree::leaf(), tree::leaf()),
                                 UINT64_C(0));
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        _stack.emplace_back(_after_first_collect_children{l, v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_collect_children>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_collect_children>(_popped).r;
      auto [l, v, _] =
          std::move(std::get<_after_first_collect_children>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_collect_children{std::move(l), v, &r,
                                                         std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_second_collect_children>(_popped).r;
      auto [l, v, _, pl] =
          std::move(std::get<_after_second_collect_children>(_popped));
      _stack.pop_back();
      std::pair<std::pair<MemSafetyProbe23::tree, MemSafetyProbe23::tree>,
                uint64_t> pr = std::move(_result);
      uint64_t s = [&]() -> uint64_t {
        auto [p, n] = std::move(pl);
        auto [_, _] = std::move(p);
        return n;
      }() + v + [&]() -> uint64_t {
        auto [p, n] = std::move(pr);
        auto [_, _] = std::move(p);
        return n;
      }();
      _result = std::make_pair(std::make_pair(*l, r), s);
    }
  }
  return _result;
}

std::pair<MemSafetyProbe23::tree, uint64_t>
MemSafetyProbe23::sum_with_acc(const MemSafetyProbe23::tree &t, uint64_t acc) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t acc;
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_sum_with_acc {
    uint64_t v;
    const MemSafetyProbe23::tree *r;
  };

  struct _after_second_sum_with_acc {
    uint64_t v;
    std::pair<MemSafetyProbe23::tree, uint64_t> sum_with_acc_result;
  };

  using _frame = std::variant<_call, _after_first_sum_with_acc,
                              _after_second_sum_with_acc>;
  std::pair<MemSafetyProbe23::tree, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{acc, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      auto [acc, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = std::make_pair(tree::leaf(), acc);
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        _stack.emplace_back(_after_first_sum_with_acc{v, r.get()});
        _stack.emplace_back(_call{acc + v, l.get()});
      }
    } else if (std::holds_alternative<_after_first_sum_with_acc>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_sum_with_acc>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_sum_with_acc>(_popped));
      _stack.pop_back();
      std::pair<MemSafetyProbe23::tree, uint64_t> pl = std::move(_result);
      _stack.emplace_back(_after_second_sum_with_acc{v, pl});
      _stack.emplace_back(_call{std::move(pl.second), &r});
    } else {
      auto [v, pl] = std::move(std::get<_after_second_sum_with_acc>(_popped));
      _stack.pop_back();
      std::pair<MemSafetyProbe23::tree, uint64_t> pr = std::move(_result);
      _result = std::make_pair(
          tree::node(std::move(pl.first), v, std::move(pr.first)),
          std::move(pr.second));
    }
  }
  return _result;
}

std::pair<uint64_t, uint64_t>
MemSafetyProbe23::interleaved_ops(const MemSafetyProbe23::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_interleaved_ops {
    uint64_t v;
    const MemSafetyProbe23::tree *r;
    uint64_t sl;
    uint64_t sr;
  };

  struct _after_second_interleaved_ops {
    uint64_t v;
    uint64_t sl;
    uint64_t sr;
    std::pair<uint64_t, uint64_t> interleaved_ops_l;
  };

  using _frame = std::variant<_call, _after_first_interleaved_ops,
                              _after_second_interleaved_ops>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        uint64_t sl = tree_sum(*l);
        uint64_t sr = tree_sum(*r);
        _stack.emplace_back(_after_first_interleaved_ops{v, r.get(), sl, sr});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_interleaved_ops>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_interleaved_ops>(_popped).r;
      auto [v, _, sl, sr] =
          std::move(std::get<_after_first_interleaved_ops>(_popped));
      _stack.pop_back();
      std::pair<uint64_t, uint64_t> pl = std::move(_result);
      _stack.emplace_back(_after_second_interleaved_ops{v, sl, sr, pl});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, sl, sr, pl] =
          std::move(std::get<_after_second_interleaved_ops>(_popped));
      _stack.pop_back();
      std::pair<uint64_t, uint64_t> pr = std::move(_result);
      _result = std::make_pair(sl + v + sr, pl.first + v + pr.first);
    }
  }
  return _result;
}

uint64_t
MemSafetyProbe23::flatten_tree_of_trees(const MemSafetyProbe23::tree &t,
                                        const MemSafetyProbe23::tree &inner) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    MemSafetyProbe23::tree inner;
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_flatten_tree_of_trees {
    const MemSafetyProbe23::tree *r;
    MemSafetyProbe23::tree inner;
  };

  struct _after_second_flatten_tree_of_trees {
    uint64_t flatten_tree_of_trees_result;
  };

  using _frame = std::variant<_call, _after_first_flatten_tree_of_trees,
                              _after_second_flatten_tree_of_trees>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{inner, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      auto [inner, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = tree_sum(inner);
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        MemSafetyProbe23::tree new_inner = tree::node(inner, v, tree::leaf());
        _stack.emplace_back(
            _after_first_flatten_tree_of_trees{r.get(), std::move(inner)});
        _stack.emplace_back(_call{std::move(new_inner), l.get()});
      }
    } else if (
            std::holds_alternative<_after_first_flatten_tree_of_trees>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_flatten_tree_of_trees>(_popped).r;
      auto [_, inner] =
          std::move(std::get<_after_first_flatten_tree_of_trees>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_flatten_tree_of_trees{_result});
      _stack.emplace_back(_call{std::move(inner), &r});
    } else {
      auto [flatten_tree_of_trees_result] =
          std::move(std::get<_after_second_flatten_tree_of_trees>(_popped));
      _stack.pop_back();
      _result = flatten_tree_of_trees_result + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe23::mixed_recurse(const MemSafetyProbe23::tree &t,
                                         uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    MemSafetyProbe23::tree t;
  };

  struct _after_first_mixed_recurse {
    uint64_t n_;
    std::shared_ptr<MemSafetyProbe23::tree> r;
  };

  struct _after_second_mixed_recurse {
    uint64_t mixed_recurse_result;
  };

  using _frame = std::variant<_call, _after_first_mixed_recurse,
                              _after_second_mixed_recurse>;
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
        if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
          _result = 0;
        } else {
          const auto &[_, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
          _stack.emplace_back(_after_first_mixed_recurse{n_, r});
          _stack.emplace_back(_call{n_, tree::node(t, v, tree::leaf())});
        }
      }
    } else if (std::holds_alternative<_after_first_mixed_recurse>(_popped)) {
      auto [n_, r] = std::move(std::get<_after_first_mixed_recurse>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_mixed_recurse{_result});
      _stack.emplace_back(_call{n_, *r});
    } else {
      auto [mixed_recurse_result] =
          std::move(std::get<_after_second_mixed_recurse>(_popped));
      _stack.pop_back();
      _result = mixed_recurse_result + _result;
    }
  }
  return _result;
}

std::pair<MemSafetyProbe23::tree, uint64_t>
MemSafetyProbe23::annotate_sizes(const MemSafetyProbe23::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe23::tree *t;
  };

  struct _after_first_annotate_sizes {
    uint64_t v;
    const MemSafetyProbe23::tree *r;
    uint64_t sl;
    uint64_t sr;
  };

  struct _after_second_annotate_sizes {
    uint64_t v;
    uint64_t sl;
    uint64_t sr;
    std::pair<MemSafetyProbe23::tree, uint64_t> annotate_sizes_l;
  };

  using _frame = std::variant<_call, _after_first_annotate_sizes,
                              _after_second_annotate_sizes>;
  std::pair<MemSafetyProbe23::tree, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe23::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe23::tree::Leaf>(t.v())) {
        _result = std::make_pair(tree::leaf(), UINT64_C(0));
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe23::tree::Node>(t.v());
        uint64_t sl = tree_size(*l);
        uint64_t sr = tree_size(*r);
        _stack.emplace_back(_after_first_annotate_sizes{v, r.get(), sl, sr});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_annotate_sizes>(_popped)) {
      const MemSafetyProbe23::tree &r =
          *std::get<_after_first_annotate_sizes>(_popped).r;
      auto [v, _, sl, sr] =
          std::move(std::get<_after_first_annotate_sizes>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_annotate_sizes{v, sl, sr, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, sl, sr, pl] =
          std::move(std::get<_after_second_annotate_sizes>(_popped));
      _stack.pop_back();
      std::pair<MemSafetyProbe23::tree, uint64_t> pr = std::move(_result);
      _result = std::make_pair(
          tree::node(std::move(pl.first), v + sl + sr, std::move(pr.first)),
          pl.second + pr.second + UINT64_C(1));
    }
  }
  return _result;
}
