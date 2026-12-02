#include "mem_safety_probe17.h"

uint64_t
MemSafetyProbe17::sum_list(const MemSafetyProbe17::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_list.
  struct _call {
    const MemSafetyProbe17::mylist<uint64_t> *l;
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
      const MemSafetyProbe17::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe17::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe17::mylist<uint64_t>::Mycons>(l.v());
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

MemSafetyProbe17::mylist<uint64_t>
MemSafetyProbe17::qtree_flatten(const MemSafetyProbe17::qtree &t) {
  // Explicit stack for the non-tail recursion of qtree_flatten.
  struct _call {
    const MemSafetyProbe17::qtree *t;
  };

  struct _after_first_qtree_flatten {
    const MemSafetyProbe17::qtree *b;
    uint64_t v;
    const MemSafetyProbe17::qtree *c;
    const MemSafetyProbe17::qtree *d;
  };

  struct _after_second_qtree_flatten {
    uint64_t v;
    const MemSafetyProbe17::qtree *c;
    const MemSafetyProbe17::qtree *d;
    MemSafetyProbe17::mylist<uint64_t> qtree_flatten_a;
  };

  struct _after_third_qtree_flatten {
    uint64_t v;
    const MemSafetyProbe17::qtree *d;
    MemSafetyProbe17::mylist<uint64_t> qtree_flatten_a;
    MemSafetyProbe17::mylist<uint64_t> qtree_flatten_b;
  };

  struct _after_fourth_qtree_flatten {
    uint64_t v;
    MemSafetyProbe17::mylist<uint64_t> qtree_flatten_a;
    MemSafetyProbe17::mylist<uint64_t> qtree_flatten_b;
    MemSafetyProbe17::mylist<uint64_t> qtree_flatten_c;
  };

  using _frame = std::variant<
      _call, _after_first_qtree_flatten, _after_second_qtree_flatten,
      _after_third_qtree_flatten, _after_fourth_qtree_flatten>;
  MemSafetyProbe17::mylist<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe17::qtree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe17::qtree::QLeaf>(t.v())) {
        _result = mylist<uint64_t>::mynil();
      } else {
        const auto &[a, b, v, c, d] =
            std::get<MemSafetyProbe17::qtree::QNode>(t.v());
        _stack.emplace_back(
            _after_first_qtree_flatten{b.get(), v, c.get(), d.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_after_first_qtree_flatten>(_popped)) {
      auto [b_ptr, v, c_ptr, d_ptr] =
          std::move(std::get<_after_first_qtree_flatten>(_popped));
      _stack.pop_back();
      const MemSafetyProbe17::qtree &b = *b_ptr;
      const MemSafetyProbe17::qtree &c = *c_ptr;
      const MemSafetyProbe17::qtree &d = *d_ptr;
      _stack.emplace_back(
          _after_second_qtree_flatten{v, &c, &d, std::move(_result)});
      _stack.emplace_back(_call{&b});
    } else if (std::holds_alternative<_after_second_qtree_flatten>(_popped)) {
      auto [v, c_ptr, d_ptr, qtree_flatten_a] =
          std::move(std::get<_after_second_qtree_flatten>(_popped));
      _stack.pop_back();
      const MemSafetyProbe17::qtree &c = *c_ptr;
      const MemSafetyProbe17::qtree &d = *d_ptr;
      _stack.emplace_back(_after_third_qtree_flatten{
          v, &d, std::move(qtree_flatten_a), std::move(_result)});
      _stack.emplace_back(_call{&c});
    } else if (std::holds_alternative<_after_third_qtree_flatten>(_popped)) {
      auto [v, d_ptr, qtree_flatten_a, qtree_flatten_b] =
          std::move(std::get<_after_third_qtree_flatten>(_popped));
      _stack.pop_back();
      const MemSafetyProbe17::qtree &d = *d_ptr;
      _stack.emplace_back(_after_fourth_qtree_flatten{
          v, std::move(qtree_flatten_a), std::move(qtree_flatten_b),
          std::move(_result)});
      _stack.emplace_back(_call{&d});
    } else {
      auto [v, qtree_flatten_a, qtree_flatten_b, qtree_flatten_c] =
          std::move(std::get<_after_fourth_qtree_flatten>(_popped));
      _stack.pop_back();
      _result =
          qtree_flatten_a.myapp(qtree_flatten_b.myapp(mylist<uint64_t>::mycons(
              v, qtree_flatten_c.myapp(std::move(_result)))));
    }
  }
  return _result;
}

MemSafetyProbe17::qtree MemSafetyProbe17::make_qtree(uint64_t n) {
  // Explicit stack for the non-tail recursion of make_qtree.
  struct _call {
    uint64_t n;
  };

  struct _after_first_make_qtree {
    uint64_t n;
    uint64_t n_;
  };

  struct _after_second_make_qtree {
    uint64_t n;
    MemSafetyProbe17::qtree make_qtree_n_;
  };

  using _frame =
      std::variant<_call, _after_first_make_qtree, _after_second_make_qtree>;
  MemSafetyProbe17::qtree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = qtree::qleaf();
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_first_make_qtree{n, n_});
        _stack.emplace_back(_call{n_});
      }
    } else if (std::holds_alternative<_after_first_make_qtree>(_popped)) {
      auto [n, n_] = std::move(std::get<_after_first_make_qtree>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_make_qtree{n, std::move(_result)});
      _stack.emplace_back(_call{n_});
    } else {
      auto [n, make_qtree_n_] =
          std::move(std::get<_after_second_make_qtree>(_popped));
      _stack.pop_back();
      _result = qtree::qnode(std::move(make_qtree_n_), qtree::qleaf(), n,
                             std::move(_result), qtree::qleaf());
    }
  }
  return _result;
}
