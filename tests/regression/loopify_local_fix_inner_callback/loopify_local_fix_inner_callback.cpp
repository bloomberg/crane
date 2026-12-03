#include "loopify_local_fix_inner_callback.h"

uint64_t LoopifyLocalFixInnerCallback::ack(std::pair<uint64_t, uint64_t> p) {
  auto f_impl = [&](auto &_self_f, uint64_t m, uint64_t n) -> uint64_t {
    auto ack_m = [&](uint64_t n0) -> uint64_t {
      // _stack holds the calls still to run and the work left after each.
      struct _call {
        uint64_t n0;
      };

      struct _after_ack_m {
        uint64_t pm;
      };

      using _frame = std::variant<_call, _after_ack_m>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{n0});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [n0] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (m == 0) {
            _result = n0 + 1;
          } else {
            uint64_t pm = m - 1;
            if (n0 == 0) {
              _result = _self_f(_self_f, pm, UINT64_C(1));
            } else {
              uint64_t pn = n0 - 1;
              _stack.emplace_back(_after_ack_m{pm});
              _stack.emplace_back(_call{pn});
            }
          }
        } else {
          auto [pm] = std::move(std::get<_after_ack_m>(_popped));
          _stack.pop_back();
          _result = _self_f(_self_f, pm, _result);
        }
      }
      return _result;
    };
    return ack_m(n);
  };
  uint64_t m0 = p.first;
  uint64_t n1 = p.second;
  return f_impl(f_impl, m0, n1);
}
