#include "loopify_class_constant_branch.h"

uint64_t LoopifyClassConstantBranch::f(uint64_t n, const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
    uint64_t n;
  };

  struct _after_f {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_f>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      auto [_, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 9;
      } else {
        uint64_t m = n - 1;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = dft_nat::dft() * n;
        } else {
          const auto &[_, r] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_f{n});
          _stack.emplace_back(_call{r.get(), m});
        }
      }
    } else {
      auto [n] = std::move(std::get<_after_f>(_popped));
      _stack.pop_back();
      _result = _result * n;
    }
  }
  return _result;
}
