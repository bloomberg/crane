#include "loopify_recursor_instantiated.h"

uint64_t
LoopifyRecursorInstantiated::size(const LoopifyRecursorInstantiated::expr &e) {
  // Explicit stack for the non-tail recursion of size.
  struct _call {
    const LoopifyRecursorInstantiated::expr *e;
  };

  struct _after_size {};

  struct _after_first_size {
    const LoopifyRecursorInstantiated::expr *e1;
    const LoopifyRecursorInstantiated::expr *e2;
  };

  struct _after_second_size {
    const LoopifyRecursorInstantiated::expr *e2;
    uint64_t size_e0;
  };

  struct _after_third_size {
    uint64_t size_e0;
    uint64_t size_e1;
  };

  struct _after_first_size_in_PairE {
    const LoopifyRecursorInstantiated::expr *e1;
  };

  struct _after_second_size_in_PairE {
    uint64_t size_e0;
  };

  struct _after_size_in_FstE {};

  using _frame =
      std::variant<_call, _after_size, _after_first_size, _after_second_size,
                   _after_third_size, _after_first_size_in_PairE,
                   _after_second_size_in_PairE, _after_size_in_FstE>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [e_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyRecursorInstantiated::expr &e = *e_ptr;
      if (std::holds_alternative<LoopifyRecursorInstantiated::expr::SuccE>(
              e.v())) {
        const auto &[e0] =
            std::get<LoopifyRecursorInstantiated::expr::SuccE>(e.v());
        _stack.emplace_back(_after_size{});
        _stack.emplace_back(_call{e0.get()});
      } else if (
          std::holds_alternative<LoopifyRecursorInstantiated::expr::Ite>(e.v())) {
        const auto &[e0, e1, e2] =
            std::get<LoopifyRecursorInstantiated::expr::Ite>(e.v());
        _stack.emplace_back(_after_first_size{e1.get(), e2.get()});
        _stack.emplace_back(_call{e0.get()});
      } else if (
          std::holds_alternative<LoopifyRecursorInstantiated::expr::PairE>(
              e.v())) {
        const auto &[e0, e1] =
            std::get<LoopifyRecursorInstantiated::expr::PairE>(e.v());
        _stack.emplace_back(_after_first_size_in_PairE{e1.get()});
        _stack.emplace_back(_call{e0.get()});
      } else if (
          std::holds_alternative<LoopifyRecursorInstantiated::expr::FstE>(e.v())) {
        const auto &[e0] =
            std::get<LoopifyRecursorInstantiated::expr::FstE>(e.v());
        _stack.emplace_back(_after_size_in_FstE{});
        _stack.emplace_back(_call{e0.get()});
      } else {
        _result = 1;
      }
    } else if (std::holds_alternative<_after_size>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      auto [e1_ptr, e2_ptr] = std::move(std::get<_after_first_size>(_popped));
      _stack.pop_back();
      const LoopifyRecursorInstantiated::expr &e1 = *e1_ptr;
      const LoopifyRecursorInstantiated::expr &e2 = *e2_ptr;
      _stack.emplace_back(_after_second_size{&e2, _result});
      _stack.emplace_back(_call{&e1});
    } else if (std::holds_alternative<_after_second_size>(_popped)) {
      auto [e2_ptr, size_e0] = std::move(std::get<_after_second_size>(_popped));
      _stack.pop_back();
      const LoopifyRecursorInstantiated::expr &e2 = *e2_ptr;
      _stack.emplace_back(_after_third_size{size_e0, _result});
      _stack.emplace_back(_call{&e2});
    } else if (std::holds_alternative<_after_third_size>(_popped)) {
      auto [size_e0, size_e1] = std::move(std::get<_after_third_size>(_popped));
      _stack.pop_back();
      _result = size_e0 + size_e1 + _result + 1;
    } else if (std::holds_alternative<_after_first_size_in_PairE>(_popped)) {
      auto [e1_ptr] = std::move(std::get<_after_first_size_in_PairE>(_popped));
      _stack.pop_back();
      const LoopifyRecursorInstantiated::expr &e1 = *e1_ptr;
      _stack.emplace_back(_after_second_size_in_PairE{_result});
      _stack.emplace_back(_call{&e1});
    } else if (std::holds_alternative<_after_second_size_in_PairE>(_popped)) {
      auto [size_e0] =
          std::move(std::get<_after_second_size_in_PairE>(_popped));
      _stack.pop_back();
      _result = size_e0 + _result + 1;
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}
