#include "loopify_local_fix_inner_callback.h"

uint64_t LoopifyLocalFixInnerCallback::ack(std::pair<uint64_t, uint64_t> p) {
  auto f_impl = [&](auto &_self_f, uint64_t m, uint64_t n) -> uint64_t {
    auto ack_m = [&](uint64_t n0) -> uint64_t {
      // Explicit stack replaces the non-tail recursion of ack_m: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        uint64_t n0;
      };

      struct _after_ack_m_in_S {
        uint64_t pm;
      };

      using _frame = std::variant<_call, _after_ack_m_in_S>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{n0});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          uint64_t n0 = _f.n0;
          if (m <= 0) {
            _result = (n0 + 1);
          } else {
            uint64_t pm = m - 1;
            if (n0 <= 0) {
              _result = _self_f(_self_f, pm, UINT64_C(1));
            } else {
              uint64_t pn = n0 - 1;
              _stack.emplace_back(_after_ack_m_in_S{pm});
              _stack.emplace_back(_call{pn});
            }
          }
        } else {
          auto _f = std::move(std::get<_after_ack_m_in_S>(_popped));
          _stack.pop_back();
          uint64_t pm = _f.pm;
          _result = _self_f(_self_f, pm, _result);
        }
      }
      return _result;
    };
    return ack_m(n);
  };
  uint64_t _lc1_m = p.first;
  uint64_t _lc1_n = p.second;
  return f_impl(f_impl, _lc1_m, _lc1_n);
}
