#include "mem_safety_probe15.h"

uint64_t
MemSafetyProbe15::sum_list(const MemSafetyProbe15::mylist<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe15::mylist<uint64_t> *l;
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
      const MemSafetyProbe15::mylist<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe15::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe15::mylist<uint64_t>::Mycons>(l.v());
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

MemSafetyProbe15::mylist<uint64_t>
MemSafetyProbe15::flatten(const MemSafetyProbe15::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe15::tree *t;
  };

  struct _after_first_flatten {
    uint64_t v;
    const MemSafetyProbe15::tree *r;
  };

  struct _after_second_flatten {
    uint64_t v;
    MemSafetyProbe15::mylist<uint64_t> flatten_l;
  };

  using _frame =
      std::variant<_call, _after_first_flatten, _after_second_flatten>;
  MemSafetyProbe15::mylist<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe15::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe15::tree::Leaf>(t.v())) {
        _result = mylist<uint64_t>::mynil();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe15::tree::Node>(t.v());
        _stack.emplace_back(_after_first_flatten{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_flatten>(_popped)) {
      const MemSafetyProbe15::tree &r =
          *std::get<_after_first_flatten>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_flatten>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_flatten{v, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, flatten_l] = std::move(std::get<_after_second_flatten>(_popped));
      _stack.pop_back();
      _result =
          flatten_l.myapp(mylist<uint64_t>::mycons(v, std::move(_result)));
    }
  }
  return _result;
}

MemSafetyProbe15::mylist<uint64_t>
MemSafetyProbe15::subtree_sums(const MemSafetyProbe15::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe15::tree *t;
  };

  struct _after_first_subtree_sums {
    std::shared_ptr<MemSafetyProbe15::tree> l;
    uint64_t v;
    const MemSafetyProbe15::tree *r;
  };

  struct _after_second_subtree_sums {
    std::shared_ptr<MemSafetyProbe15::tree> l;
    uint64_t v;
    const MemSafetyProbe15::tree *r;
    MemSafetyProbe15::mylist<uint64_t> subtree_sums_l;
  };

  using _frame = std::variant<_call, _after_first_subtree_sums,
                              _after_second_subtree_sums>;
  MemSafetyProbe15::mylist<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe15::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe15::tree::Leaf>(t.v())) {
        _result = mylist<uint64_t>::mynil();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe15::tree::Node>(t.v());
        _stack.emplace_back(_after_first_subtree_sums{l, v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_subtree_sums>(_popped)) {
      const MemSafetyProbe15::tree &r =
          *std::get<_after_first_subtree_sums>(_popped).r;
      auto [l, v, _] = std::move(std::get<_after_first_subtree_sums>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_subtree_sums{std::move(l), v, &r, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      const MemSafetyProbe15::tree &r =
          *std::get<_after_second_subtree_sums>(_popped).r;
      auto [l, v, _, subtree_sums_l] =
          std::move(std::get<_after_second_subtree_sums>(_popped));
      _stack.pop_back();
      _result =
          mylist<uint64_t>::mycons(l->tree_sum() + v + r.tree_sum(),
                                   subtree_sums_l.myapp(std::move(_result)));
    }
  }
  return _result;
}

MemSafetyProbe15::tree MemSafetyProbe15::left_spine(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe15::tree> _root{};
  std::shared_ptr<MemSafetyProbe15::tree> *_write = nullptr;
  while (n != 0) {
    auto _cell = MemSafetyProbe15::tree::Node(
        nullptr, n, std::make_shared<MemSafetyProbe15::tree>(tree::leaf()));
    MemSafetyProbe15::tree &_node =
        _write ? *(*_write = std::make_shared<MemSafetyProbe15::tree>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<MemSafetyProbe15::tree::Node>(_node.v_mut()).a0;
    --n;
  }
  auto _value = tree::leaf();
  (_write ? *(*_write =
                  std::make_shared<MemSafetyProbe15::tree>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

MemSafetyProbe15::tree MemSafetyProbe15::make_tree(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_first_make_tree {
    uint64_t n;
    uint64_t n_;
  };

  struct _after_second_make_tree {
    uint64_t n;
    MemSafetyProbe15::tree make_tree_n_;
  };

  using _frame =
      std::variant<_call, _after_first_make_tree, _after_second_make_tree>;
  MemSafetyProbe15::tree _result{};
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
        _stack.emplace_back(_after_first_make_tree{n, n_});
        _stack.emplace_back(_call{n_});
      }
    } else if (std::holds_alternative<_after_first_make_tree>(_popped)) {
      auto [n, n_] = std::move(std::get<_after_first_make_tree>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_make_tree{n, std::move(_result)});
      _stack.emplace_back(_call{n_});
    } else {
      auto [n, make_tree_n_] =
          std::move(std::get<_after_second_make_tree>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(make_tree_n_), n, std::move(_result));
    }
  }
  return _result;
}
