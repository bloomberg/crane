#include "loopify_match_arg.h"

uint64_t LoopifyMatchArg::count_dots(const List<LoopifyMatchArg::Cell> &xs) {
  // _stack holds the calls still to run and the work left after each.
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
      const List<LoopifyMatchArg::Cell> &xs = *std::get<_call>(_popped).xs;
      _stack.pop_back();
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
  std::size_t _pending = 0;
  const List<LoopifyMatchArg::Cell> *cur_xs = &xs;
  while (const auto *c =
             std::get_if<List<LoopifyMatchArg::Cell>::Cons>(&cur_xs->v())) {
    const auto &[_, rest] = *c;
    ++_pending;
    cur_xs = rest.get();
  }
  return _pending;
}
