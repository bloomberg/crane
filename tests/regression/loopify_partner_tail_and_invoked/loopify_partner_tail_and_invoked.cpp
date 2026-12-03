#include "loopify_partner_tail_and_invoked.h"

uint64_t LoopifyPartnerTailAndInvoked::walk(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _call_step_entry {
    uint64_t n0;
  };

  struct _after_walk {};

  struct _after_step_entry {};

  struct _after_walk_in_S {};

  using _frame = std::variant<_call, _call_step_entry, _after_walk,
                              _after_step_entry, _after_walk_in_S>;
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
        if (m % 2 == 0) {
          if (m == 0) {
            _result = 1;
          } else {
            uint64_t m0 = m - 1;
            _stack.emplace_back(_after_walk{});
            _stack.emplace_back(_call{m0});
          }
        } else {
          _stack.emplace_back(_after_step_entry{});
          _stack.emplace_back(_call_step_entry{m});
        }
      }
    } else if (std::holds_alternative<_call_step_entry>(_popped)) {
      auto [n0] = std::move(std::get<_call_step_entry>(_popped));
      _stack.pop_back();
      if (n0 == 0) {
        _result = 1;
      } else {
        uint64_t m = n0 - 1;
        _stack.emplace_back(_after_walk_in_S{});
        _stack.emplace_back(_call{m});
      }
    } else if (std::holds_alternative<_after_walk>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else if (std::holds_alternative<_after_step_entry>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}

uint64_t LoopifyPartnerTailAndInvoked::step(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _call_walk_entry {
    uint64_t n0;
  };

  struct _after_walk_entry {};

  struct _after_step {};

  using _frame =
      std::variant<_call, _call_walk_entry, _after_walk_entry, _after_step>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 1;
      } else {
        uint64_t m = n - 1;
        _stack.emplace_back(_after_walk_entry{});
        _stack.emplace_back(_call_walk_entry{m});
      }
    } else if (std::holds_alternative<_call_walk_entry>(_popped)) {
      auto [n0] = std::move(std::get<_call_walk_entry>(_popped));
      _stack.pop_back();
      if (n0 == 0) {
        _result = 0;
      } else {
        uint64_t m = n0 - 1;
        if (!(m % 2 == 0)) {
          _stack.emplace_back(_after_step{});
        }
        _stack.emplace_back(_call{m});
      }
    } else if (std::holds_alternative<_after_walk_entry>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}
