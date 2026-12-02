#include "loopify_itree_seq.h"

uint64_t LoopifyItreeSeq::count_down(uint64_t n) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  while (n != 0) {
    ++cur_acc;
    --n;
  }
  return cur_acc;
}

uint64_t LoopifyItreeSeq::sum_to(uint64_t n) {
  uint64_t acc = 0;
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  while (n != 0) {
    uint64_t k_ = n - 1;
    cur_acc = cur_acc + n;
    n = k_;
  }
  return cur_acc;
}

List<uint64_t> LoopifyItreeSeq::countdown_list(uint64_t n) {
  // Explicit stack for the non-tail recursion of countdown_list.
  struct _call {
    uint64_t n;
  };

  struct _after_countdown_list {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_countdown_list>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::cons(UINT64_C(0), List<uint64_t>::nil());
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_countdown_list{n});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [n] = std::move(std::get<_after_countdown_list>(_popped));
      _stack.pop_back();
      List<uint64_t> rest = std::move(_result);
      _result = List<uint64_t>::cons(n, std::move(rest));
    }
  }
  return _result;
}

uint64_t LoopifyItreeSeq::delay_ret(uint64_t n, uint64_t v) {
  // Tail recursion as a loop.
  while (n != 0) {
    --n;
  }
  return v;
}

void LoopifyItreeSeq::spin() {
  // Tail recursion as a loop.
  while (true) {
  }
}

void LoopifyItreeSeq::forever(uint64_t) {
  // Tail recursion as a loop.
  while (true) {
  }
}

uint64_t LoopifyItreeSeq::test_count_5() { return count_down(5); }

uint64_t LoopifyItreeSeq::test_sum_10() { return sum_to(10); }

List<uint64_t> LoopifyItreeSeq::test_clist_4() { return countdown_list(4); }

uint64_t LoopifyItreeSeq::test_delay() { return delay_ret(5, 42); }
