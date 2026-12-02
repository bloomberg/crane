#include "loopify_match_arg.h"

uint64_t LoopifyMatchArg::count_dots(const List<LoopifyMatchArg::Cell> &xs) {
  // Explicit stack for the non-tail recursion of count_dots.
  struct _call {
    const List<LoopifyMatchArg::Cell> *xs;
  };

  struct _after_count_dots {};

  using _frame = std::variant<_call, _after_count_dots>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&xs});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [xs_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<LoopifyMatchArg::Cell> &xs = *xs_ptr;
      if (std::holds_alternative<List<LoopifyMatchArg::Cell>::Nil>(xs.v())) {
        _result = 0;
      } else {
        const auto &[c, rest] =
            std::get<List<LoopifyMatchArg::Cell>::Cons>(xs.v());
        switch (c) {
        case Cell::DOT: {
          _stack.emplace_back(_after_count_dots{});
          _stack.emplace_back(_call{rest.get()});
          break;
        }
        default: {
          _stack.emplace_back(_call{rest.get()});
        }
        }
      }
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}

uint64_t LoopifyMatchArg::my_length(const List<LoopifyMatchArg::Cell> &xs) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const List<LoopifyMatchArg::Cell> *cur_xs = &xs;
  while (true) {
    if (std::holds_alternative<List<LoopifyMatchArg::Cell>::Nil>(cur_xs->v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[_, rest] =
          std::get<List<LoopifyMatchArg::Cell>::Cons>(cur_xs->v());
      ++_pending;
      cur_xs = rest.get();
    }
  }
}
