#include "mem_safety_probe24.h"

uint64_t
MemSafetyProbe24::sum_list(const MemSafetyProbe24::mylist<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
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
      const MemSafetyProbe24::mylist<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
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
  // _stack holds the calls still to run and the work left after each.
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
      const MemSafetyProbe24::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe24::tree::Leaf>(t.v())) {
        _result = mylist<uint64_t>::mynil();
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe24::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_to_list{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_to_list>(_popped)) {
      const MemSafetyProbe24::tree &r =
          *std::get<_after_first_tree_to_list>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_tree_to_list>(_popped));
      _stack.pop_back();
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
  MemSafetyProbe24::tree cur_acc = std::move(acc);
  const MemSafetyProbe24::mylist<uint64_t> *cur_l = &l;
  while (
      const auto *m =
          std::get_if<MemSafetyProbe24::mylist<uint64_t>::Mycons>(&cur_l->v())) {
    const auto &[x, xs] = *m;
    cur_acc = tree::node(std::move(cur_acc), x, tree::leaf());
    cur_l = xs.get();
  }
  return cur_acc;
}

MemSafetyProbe24::mylist<std::pair<uint64_t, uint64_t>>
MemSafetyProbe24::zip_trees(const MemSafetyProbe24::tree &t1,
                            const MemSafetyProbe24::tree &t2) {
  // _stack holds the calls still to run and the work left after each.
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
      const MemSafetyProbe24::tree &t2 = *std::get<_call>(_popped).t2;
      const MemSafetyProbe24::tree &t1 = *std::get<_call>(_popped).t1;
      _stack.pop_back();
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
      const MemSafetyProbe24::tree &r1 =
          *std::get<_after_first_zip_trees>(_popped).r1;
      const MemSafetyProbe24::tree &r2 =
          *std::get<_after_first_zip_trees>(_popped).r2;
      auto [v1, _, v2, _] =
          std::move(std::get<_after_first_zip_trees>(_popped));
      _stack.pop_back();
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
