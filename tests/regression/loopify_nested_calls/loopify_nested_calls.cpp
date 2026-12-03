#include "loopify_nested_calls.h"

uint64_t sum_signum(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_sum_signum {
    uint64_t n_;
  };

  using _frame = std::variant<_call, _after_sum_signum>;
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
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_sum_signum{n_});
        _stack.emplace_back(_call{n_});
      }
    } else {
      auto [n_] = std::move(std::get<_after_sum_signum>(_popped));
      _stack.pop_back();
      uint64_t here;
      if (n_ == UINT64_C(0)) {
        here = 0;
      } else {
        here = 1;
      }
      _result = _result + here;
    }
  }
  return _result;
}

List<uint64_t> down_let(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_down_let {
    uint64_t n_;
  };

  using _frame = std::variant<_call, _after_down_let>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t n_ = n - 1;
        List<uint64_t> rest;
        if (n_ == 0) {
          rest = List<uint64_t>::nil();
          _result = List<uint64_t>::cons(n_, std::move(rest));
        } else {
          _stack.emplace_back(_after_down_let{n_});
          _stack.emplace_back(_call{n_});
        }
      }
    } else {
      auto [n_] = std::move(std::get<_after_down_let>(_popped));
      _stack.pop_back();
      auto rest = std::move(_result);
      _result = List<uint64_t>::cons(n_, std::move(rest));
    }
  }
  return _result;
}

List<uint64_t> down_inline(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_down_inline {
    uint64_t n_;
  };

  using _frame = std::variant<_call, _after_down_inline>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t n_ = n - 1;
        List<uint64_t> _tmp1;
        if (n_ == 0) {
          _tmp1 = List<uint64_t>::nil();
          _result = List<uint64_t>::cons(n_, std::move(_tmp1));
        } else {
          _stack.emplace_back(_after_down_inline{n_});
          _stack.emplace_back(_call{n_});
        }
      }
    } else {
      auto [n_] = std::move(std::get<_after_down_inline>(_popped));
      _stack.pop_back();
      _result = List<uint64_t>::cons(n_, std::move(_result));
    }
  }
  return _result;
}
