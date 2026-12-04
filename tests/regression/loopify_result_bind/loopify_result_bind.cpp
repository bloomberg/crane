#include "loopify_result_bind.h"

std::optional<uint64_t>
LoopifyResultBind::eval(const LoopifyResultBind::expr &e) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyResultBind::expr *e;
  };

  struct _after_first_eval {
    const LoopifyResultBind::expr *b;
  };

  struct _after_second_eval {
    uint64_t a0;
  };

  using _frame = std::variant<_call, _after_first_eval, _after_second_eval>;
  std::optional<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyResultBind::expr &e = *std::get<_call>(_popped).e;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyResultBind::expr::Lit>(e.v())) {
        const auto &[n] = std::get<LoopifyResultBind::expr::Lit>(e.v());
        _result = std::make_optional<uint64_t>(n);
      } else if (std::holds_alternative<LoopifyResultBind::expr::Add>(e.v())) {
        const auto &[a, b] = std::get<LoopifyResultBind::expr::Add>(e.v());
        _stack.emplace_back(_after_first_eval{b.get()});
        _stack.emplace_back(_call{a.get()});
      } else {
        _result = std::optional<uint64_t>();
      }
    } else if (std::holds_alternative<_after_first_eval>(_popped)) {
      const LoopifyResultBind::expr &b =
          *std::get<_after_first_eval>(_popped).b;
      _stack.pop_back();
      std::optional<uint64_t> _tmp2 = std::move(_result);
      if (_tmp2.has_value()) {
        const uint64_t &a0 = *_tmp2;
        _stack.emplace_back(_after_second_eval{a0});
        _stack.emplace_back(_call{&b});
      } else {
        _result = std::optional<uint64_t>();
      }
    } else {
      auto [a0] = std::move(std::get<_after_second_eval>(_popped));
      _stack.pop_back();
      _result = bind<uint64_t, uint64_t>(_result, [=](uint64_t y) {
        return std::make_optional<uint64_t>(a0 + y);
      });
    }
  }
  return _result;
}
