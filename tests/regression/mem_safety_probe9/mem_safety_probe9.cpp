#include "mem_safety_probe9.h"

uint64_t MemSafetyProbe9::sum_fns(
    const MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> &l) {
  // Explicit stack for the non-tail recursion of sum_fns.
  struct _call {
    const MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> *l;
  };

  struct _after_sum_fns {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_sum_fns>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            l.v());
        _stack.emplace_back(_after_sum_fns{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_sum_fns>(_popped));
      _stack.pop_back();
      _result = f(UINT64_C(0)) + _result;
    }
  }
  return _result;
}

MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe9::collect_subtree_sums(
    const MemSafetyProbe9::tree &t,
    MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  // Explicit stack for the non-tail recursion of collect_subtree_sums.
  struct _call {
    MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> acc;
    const MemSafetyProbe9::tree *t;
  };

  struct _after_first_collect_subtree_sums {
    const MemSafetyProbe9::tree *l;
  };

  using _frame = std::variant<_call, _after_first_collect_subtree_sums>;
  MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(acc), &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [acc, t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe9::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe9::tree::Leaf>(t.v())) {
        _result = std::move(acc);
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe9::tree::Node>(t.v());
        const MemSafetyProbe9::tree &l_value = *l;
        const MemSafetyProbe9::tree &r_value = *r;
        crane::fn<uint64_t(uint64_t)> f =
            [=, l_value = l_value, r_value = r_value](uint64_t) {
              return l_value.tree_sum() + v + r_value.tree_sum();
            };
        _stack.emplace_back(_after_first_collect_subtree_sums{l.get()});
        _stack.emplace_back(
            _call{mylist<crane::fn<uint64_t(uint64_t)>>::mycons(std::move(f),
                                                                std::move(acc)),
                  r.get()});
      }
    } else {
      auto [l_ptr] =
          std::move(std::get<_after_first_collect_subtree_sums>(_popped));
      _stack.pop_back();
      const MemSafetyProbe9::tree &l = *l_ptr;
      const MemSafetyProbe9::tree &l_value = l;
      _stack.emplace_back(_call{std::move(_result), &l_value});
    }
  }
  return _result;
}

MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe9::collect_left_sums(
    const MemSafetyProbe9::tree &t,
    MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  // Explicit stack for the non-tail recursion of collect_left_sums.
  struct _call {
    MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> acc;
    const MemSafetyProbe9::tree *t;
  };

  struct _after_first_collect_left_sums {
    const MemSafetyProbe9::tree *l;
  };

  using _frame = std::variant<_call, _after_first_collect_left_sums>;
  MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(acc), &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [acc, t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe9::tree &t = *t_ptr;
      if (std::holds_alternative<MemSafetyProbe9::tree::Leaf>(t.v())) {
        _result = std::move(acc);
      } else {
        const auto &[l, _, r] = std::get<MemSafetyProbe9::tree::Node>(t.v());
        const MemSafetyProbe9::tree &l_value = *l;
        const MemSafetyProbe9::tree &r_value = *r;
        crane::fn<uint64_t(uint64_t)> f =
            [=, l_value = l_value](uint64_t) { return l_value.tree_sum(); };
        _stack.emplace_back(_after_first_collect_left_sums{l.get()});
        _stack.emplace_back(
            _call{mylist<crane::fn<uint64_t(uint64_t)>>::mycons(std::move(f),
                                                                std::move(acc)),
                  r.get()});
      }
    } else {
      auto [l_ptr] =
          std::move(std::get<_after_first_collect_left_sums>(_popped));
      _stack.pop_back();
      const MemSafetyProbe9::tree &l = *l_ptr;
      const MemSafetyProbe9::tree &l_value = l;
      _stack.emplace_back(_call{std::move(_result), &l_value});
    }
  }
  return _result;
}

MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe9::list_accum_closures(
    const MemSafetyProbe9::mylist<uint64_t> &l,
    MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  // Tail recursion as a loop.
  MemSafetyProbe9::mylist<crane::fn<uint64_t(uint64_t)>> cur_acc =
      std::move(acc);
  const MemSafetyProbe9::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe9::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      return cur_acc;
    } else {
      const auto &[x, xs] =
          std::get<MemSafetyProbe9::mylist<uint64_t>::Mycons>(cur_l->v());
      const MemSafetyProbe9::mylist<uint64_t> &xs_value = *xs;
      uint64_t tail_len = xs_value.length();
      crane::fn<uint64_t(uint64_t)> f = [=](uint64_t) { return x * tail_len; };
      cur_acc = mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
          std::move(f), std::move(cur_acc));
      cur_l = &xs_value;
    }
  }
}

MemSafetyProbe9::tree MemSafetyProbe9::make_balanced(uint64_t n) {
  // Explicit stack for the non-tail recursion of make_balanced.
  struct _call {
    uint64_t n;
  };

  struct _after_first_make_balanced {
    uint64_t n;
    uint64_t n_;
  };

  struct _after_second_make_balanced {
    uint64_t n;
    MemSafetyProbe9::tree make_balanced_n_;
  };

  using _frame = std::variant<_call, _after_first_make_balanced,
                              _after_second_make_balanced>;
  MemSafetyProbe9::tree _result{};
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
        _stack.emplace_back(_after_first_make_balanced{n, n_});
        _stack.emplace_back(_call{n_});
      }
    } else if (std::holds_alternative<_after_first_make_balanced>(_popped)) {
      auto [n, n_] = std::move(std::get<_after_first_make_balanced>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_make_balanced{n, std::move(_result)});
      _stack.emplace_back(_call{n_});
    } else {
      auto [n, make_balanced_n_] =
          std::move(std::get<_after_second_make_balanced>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(make_balanced_n_), n, std::move(_result));
    }
  }
  return _result;
}
