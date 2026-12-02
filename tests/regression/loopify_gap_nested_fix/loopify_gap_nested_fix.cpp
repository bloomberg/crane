#include "loopify_gap_nested_fix.h"

uint64_t LoopifyGapNestedFix::rose_sum(const LoopifyGapNestedFix::rose &r) {
  // Explicit stack for the non-tail recursion of rose_sum.
  struct _call {
    const LoopifyGapNestedFix::rose *r;
  };

  struct _call_sum_list {
    const List<LoopifyGapNestedFix::rose> *l;
  };

  struct _after_sum_list {
    uint64_t n;
  };

  struct _after_first_rose_sum {
    const List<LoopifyGapNestedFix::rose> *xs;
  };

  struct _after_second_sum_list {
    uint64_t rose_sum_x;
  };

  using _frame = std::variant<_call, _call_sum_list, _after_sum_list,
                              _after_first_rose_sum, _after_second_sum_list>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&r});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [r_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyGapNestedFix::rose &r = *r_ptr;
      const auto &[n, children] =
          std::get<LoopifyGapNestedFix::rose::Rose0>(r.v());
      _stack.emplace_back(_after_sum_list{n});
      _stack.emplace_back(_call_sum_list{children.get()});
    } else if (std::holds_alternative<_call_sum_list>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call_sum_list>(_popped));
      _stack.pop_back();
      const List<LoopifyGapNestedFix::rose> &l = *l_ptr;
      if (std::holds_alternative<List<LoopifyGapNestedFix::rose>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<List<LoopifyGapNestedFix::rose>::Cons>(l.v());
        _stack.emplace_back(_after_first_rose_sum{xs.get()});
        _stack.emplace_back(_call{&x});
      }
    } else if (std::holds_alternative<_after_sum_list>(_popped)) {
      auto [n] = std::move(std::get<_after_sum_list>(_popped));
      _stack.pop_back();
      _result = n + _result;
    } else if (std::holds_alternative<_after_first_rose_sum>(_popped)) {
      auto [xs_ptr] = std::move(std::get<_after_first_rose_sum>(_popped));
      _stack.pop_back();
      const List<LoopifyGapNestedFix::rose> &xs = *xs_ptr;
      _stack.emplace_back(_after_second_sum_list{_result});
      _stack.emplace_back(_call_sum_list{&xs});
    } else {
      auto [rose_sum_x] = std::move(std::get<_after_second_sum_list>(_popped));
      _stack.pop_back();
      _result = rose_sum_x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyGapNestedFix::rose_sum_sample() {
  return rose_sum(sample_tree);
}
