#include "mem_safety_probe24.h"

uint64_t
MemSafetyProbe24::sum_list(const MemSafetyProbe24::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_list.
  struct _call {
    const MemSafetyProbe24::mylist<uint64_t> *l;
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
      const MemSafetyProbe24::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe24::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe24::mylist<uint64_t>::Mycons>(l.v());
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

MemSafetyProbe24::mylist<uint64_t>
MemSafetyProbe24::tree_to_list(const MemSafetyProbe24::tree &t) {
  // Explicit stack for the non-tail recursion of tree_to_list.
  struct _call {
    const MemSafetyProbe24::tree *t;
  };

  struct _after_first_tree_to_list {
    uint64_t v;
    const MemSafetyProbe24::tree *r;
  };

  struct _after_second_tree_to_list {
    uint64_t v;
    MemSafetyProbe24::mylist<uint64_t> tree_to_list_l;
  };

  using _frame = std::variant<_call, _after_first_tree_to_list,
                              _after_second_tree_to_list>;
  MemSafetyProbe24::mylist<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe24::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe24::tree::Leaf>(t.v())) {
        _result = mylist<uint64_t>::mynil();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe24::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_to_list{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_to_list>(_popped)) {
      auto [v, r_ptr] = std::move(std::get<_after_first_tree_to_list>(_popped));
      _stack.pop_back();
      const MemSafetyProbe24::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_tree_to_list{v, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, tree_to_list_l] =
          std::move(std::get<_after_second_tree_to_list>(_popped));
      _stack.pop_back();
      _result =
          tree_to_list_l.app(mylist<uint64_t>::mycons(v, std::move(_result)));
    }
  }
  return _result;
}

MemSafetyProbe24::tree
MemSafetyProbe24::list_to_tree(const MemSafetyProbe24::mylist<uint64_t> &l,
                               MemSafetyProbe24::tree acc) {
  // Tail recursion as a loop.
  MemSafetyProbe24::tree cur_acc = std::move(acc);
  const MemSafetyProbe24::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe24::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      return cur_acc;
    } else {
      const auto &[x, xs] =
          std::get<MemSafetyProbe24::mylist<uint64_t>::Mycons>(cur_l->v());
      cur_acc = tree::node(std::move(cur_acc), x, tree::leaf());
      cur_l = xs.get();
    }
  }
}

MemSafetyProbe24::mylist<std::pair<uint64_t, uint64_t>>
MemSafetyProbe24::zip_trees(const MemSafetyProbe24::tree &t1,
                            const MemSafetyProbe24::tree &t2) {
  // Explicit stack for the non-tail recursion of zip_trees.
  struct _call {
    const MemSafetyProbe24::tree *t2;
    const MemSafetyProbe24::tree *t1;
  };

  struct _after_first_zip_trees {
    uint64_t v1;
    const MemSafetyProbe24::tree *r1;
    uint64_t v2;
    const MemSafetyProbe24::tree *r2;
  };

  struct _after_second_zip_trees {
    uint64_t v1;
    uint64_t v2;
    MemSafetyProbe24::mylist<std::pair<uint64_t, uint64_t>> zip_trees_result;
  };

  using _frame =
      std::variant<_call, _after_first_zip_trees, _after_second_zip_trees>;
  MemSafetyProbe24::mylist<std::pair<uint64_t, uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t2, &t1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t2_ptr, t1_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe24::tree &t2 = *t2_ptr;
      const MemSafetyProbe24::tree &t1 = *t1_ptr;
      if (std::holds_alternative<MemSafetyProbe24::tree::Leaf>(t1.v())) {
        _result = mylist<std::pair<uint64_t, uint64_t>>::mynil();
      } else {
        const auto &[l1, v1, r1] =
            std::get<MemSafetyProbe24::tree::Node>(t1.v());
        if (std::holds_alternative<MemSafetyProbe24::tree::Leaf>(t2.v())) {
          _result = mylist<std::pair<uint64_t, uint64_t>>::mynil();
        } else {
          const auto &[l2, v2, r2] =
              std::get<MemSafetyProbe24::tree::Node>(t2.v());
          _stack.emplace_back(
              _after_first_zip_trees{v1, r1.get(), v2, r2.get()});
          _stack.emplace_back(_call{l2.get(), l1.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_zip_trees>(_popped)) {
      auto [v1, r1_ptr, v2, r2_ptr] =
          std::move(std::get<_after_first_zip_trees>(_popped));
      _stack.pop_back();
      const MemSafetyProbe24::tree &r1 = *r1_ptr;
      const MemSafetyProbe24::tree &r2 = *r2_ptr;
      _stack.emplace_back(_after_second_zip_trees{v1, v2, std::move(_result)});
      _stack.emplace_back(_call{&r2, &r1});
    } else {
      auto [v1, v2, zip_trees_result] =
          std::move(std::get<_after_second_zip_trees>(_popped));
      _stack.pop_back();
      _result =
          zip_trees_result.app(mylist<std::pair<uint64_t, uint64_t>>::mycons(
              std::make_pair(v1, v2), std::move(_result)));
    }
  }
  return _result;
}
