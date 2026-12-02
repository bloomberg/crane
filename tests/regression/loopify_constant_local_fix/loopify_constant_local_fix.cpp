#include "loopify_constant_local_fix.h"

uint64_t LoopifyConstantLocalFix::from_n(uint64_t n) {
  return [&]() {
    auto go = [&](const List<uint64_t> &l) -> List<uint64_t> {
      // Explicit stack for the non-tail recursion of go.
      struct _call {
        const List<uint64_t> *l;
      };

      struct _after_go {
        uint64_t x;
      };

      using _frame = std::variant<_call, _after_go>;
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
            _result = List<uint64_t>::nil();
          } else {
            const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
            _stack.emplace_back(_after_go{x});
            _stack.emplace_back(_call{rest.get()});
          }
        } else {
          auto [x] = std::move(std::get<_after_go>(_popped));
          _stack.pop_back();
          _result = List<uint64_t>::cons(x, std::move(_result));
        }
      }
      return _result;
    };
    return go(ListDef::repeat<uint64_t>(UINT64_C(1), n));
  }().length();
}

uint64_t Nat::pow(uint64_t n, uint64_t m) {
  // Explicit stack for the non-tail recursion of pow.
  struct _call {
    uint64_t m;
  };

  struct _after_pow {};

  using _frame = std::variant<_call, _after_pow>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [m] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (m == 0) {
        _result = 1;
      } else {
        uint64_t m0 = m - 1;
        _stack.emplace_back(_after_pow{});
        _stack.emplace_back(_call{m0});
      }
    } else {
      _stack.pop_back();
      _result = n * _result;
    }
  }
  return _result;
}
