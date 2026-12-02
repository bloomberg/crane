#include "loopify_class_method_frame_save.h"

bool LoopifyClassMethodFrameSave::g(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of g.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_g {
    crane::fn<uint64_t(bool)> sz0;
  };

  using _frame = std::variant<_call, _after_g>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = true;
      } else {
        const auto &[_, r] = std::get<List<uint64_t>::Cons>(l.v());
        crane::fn<uint64_t(bool)> sz0 = sz_bool::sz;
        _stack.emplace_back(_after_g{std::move(sz0)});
        _stack.emplace_back(_call{r.get()});
      }
    } else {
      auto [sz0] = std::move(std::get<_after_g>(_popped));
      _stack.pop_back();
      _result = 1 <= sz0(_result);
    }
  }
  return _result;
}

uint64_t LoopifyClassMethodFrameSave::h(uint64_t n) {
  // Explicit stack for the non-tail recursion of h.
  struct _call {
    uint64_t n;
  };

  struct _after_h {
    crane::fn<uint64_t(uint64_t)> sz0;
    crane::fn<uint64_t(uint64_t)> sz1;
  };

  using _frame = std::variant<_call, _after_h>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 0;
      } else {
        uint64_t m = n - 1;
        crane::fn<uint64_t(uint64_t)> sz0 = sz_nat::sz;
        crane::fn<uint64_t(uint64_t)> sz1 = sz_nat::sz;
        _stack.emplace_back(_after_h{std::move(sz0), std::move(sz1)});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [sz0, sz1] = std::move(std::get<_after_h>(_popped));
      _stack.pop_back();
      _result = sz0(sz1(_result));
    }
  }
  return _result;
}
