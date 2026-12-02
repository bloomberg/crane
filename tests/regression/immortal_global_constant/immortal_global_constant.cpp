#include "immortal_global_constant.h"

ImmortalGlobalConstant::tree ImmortalGlobalConstant::full(uint64_t d) {
  // Explicit stack for the non-tail recursion of full.
  struct _call {
    uint64_t d;
  };

  struct _after_first_full {
    uint64_t d;
    uint64_t k;
  };

  struct _after_second_full {
    uint64_t d;
    ImmortalGlobalConstant::tree full_k;
  };

  using _frame = std::variant<_call, _after_first_full, _after_second_full>;
  ImmortalGlobalConstant::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{d});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [d] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      if (d == 0) {
        _result = tree::leaf();
      } else {
        uint64_t k = d - 1;
        _stack.emplace_back(_after_first_full{d, k});
        _stack.emplace_back(_call{k});
      }
    } else if (crane::holds_alternative<_after_first_full>(_popped)) {
      auto [d, k] = std::move(crane::get<_after_first_full>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_full{d, std::move(_result)});
      _stack.emplace_back(_call{k});
    } else {
      auto [d, full_k] = std::move(crane::get<_after_second_full>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(full_k), d, std::move(_result));
    }
  }
  return _result;
}

uint64_t ImmortalGlobalConstant::size(const ImmortalGlobalConstant::tree &t) {
  // Explicit stack for the non-tail recursion of size.
  struct _call {
    const ImmortalGlobalConstant::tree *t;
  };

  struct _after_first_size {
    const ImmortalGlobalConstant::tree *r;
  };

  struct _after_second_size {
    uint64_t size_l;
  };

  using _frame = std::variant<_call, _after_first_size, _after_second_size>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const ImmortalGlobalConstant::tree &t = *t_ptr;
      if (crane::holds_alternative<ImmortalGlobalConstant::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] =
            crane::get<ImmortalGlobalConstant::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (crane::holds_alternative<_after_first_size>(_popped)) {
      auto [r_ptr] = std::move(crane::get<_after_first_size>(_popped));
      _stack.pop_back();
      const ImmortalGlobalConstant::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_size{_result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [size_l] = std::move(crane::get<_after_second_size>(_popped));
      _stack.pop_back();
      _result = size_l + _result + 1;
    }
  }
  return _result;
}

List<uint64_t> ImmortalGlobalConstant::upto(uint64_t n, List<uint64_t> acc) {
  // Tail recursion as a loop.
  List<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t k = n - 1;
    cur_acc = List<uint64_t>::cons(n, std::move(cur_acc));
    n = k;
  }
  return cur_acc;
}

ImmortalGlobalConstant::tree ImmortalGlobalConstant::fresh(uint64_t d) {
  return full(d);
}

uint64_t ImmortalGlobalConstant::sizes(uint64_t n) {
  return upto(n, List<uint64_t>::nil()).template fold_left<uint64_t>(
      [](uint64_t acc, uint64_t) { return acc + size(table); },
      UINT64_C(0));
}
