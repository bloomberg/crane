#include "loopify_local_fix_outer_call.h"

List<uint64_t> LoopifyLocalFixOuterCall::g(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of g.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _call_go {
    List<uint64_t> acc;
    const List<uint64_t> *m;
    std::shared_ptr<List<uint64_t>> r;
  };

  struct _after_first_g {
    std::shared_ptr<List<uint64_t>> r;
    uint64_t e;
    const List<uint64_t> *rest;
  };

  using _frame = std::variant<_call, _call_go, _after_first_g>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::move(l);
      } else {
        const auto &[_, r] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_call_go{List<uint64_t>::nil(), &l, r});
      }
    } else if (std::holds_alternative<_call_go>(_popped)) {
      auto [acc, m_ptr, r] = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      const List<uint64_t> &m = *m_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(m.v())) {
        _result = std::move(acc);
      } else {
        const auto &[e, rest] = std::get<List<uint64_t>::Cons>(m.v());
        _stack.emplace_back(_after_first_g{r, e, rest.get()});
        _stack.emplace_back(_call{crane_raw(r)});
      }
    } else {
      auto [r, e, rest_ptr] = std::move(std::get<_after_first_g>(_popped));
      _stack.pop_back();
      const List<uint64_t> &rest = *rest_ptr;
      _stack.emplace_back(_call_go{List<uint64_t>::cons(e, std::move(_result)),
                                   &rest, std::move(r)});
    }
  }
  return _result;
}
