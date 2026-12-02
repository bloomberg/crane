#include "loopify_coerced_scrutinee.h"

crane::obj
LoopifyCoercedScrutinee::eval(const LoopifyCoercedScrutinee::expr &e) {
  // Explicit stack for the non-tail recursion of eval.
  struct _call {
    const LoopifyCoercedScrutinee::expr *e;
  };

  struct _after_first_eval {
    const LoopifyCoercedScrutinee::expr *t;
    const LoopifyCoercedScrutinee::expr *f;
  };

  struct _after_eval {};

  using _frame = std::variant<_call, _after_first_eval, _after_eval>;
  crane::obj _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [e_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyCoercedScrutinee::expr &e = *e_ptr;
      if (std::holds_alternative<LoopifyCoercedScrutinee::expr::Lit>(e.v())) {
        const auto &[n] = std::get<LoopifyCoercedScrutinee::expr::Lit>(e.v());
        _result = std::move(n);
      } else if (
              std::holds_alternative<LoopifyCoercedScrutinee::expr::Bl>(e.v())) {
        const auto &[b] = std::get<LoopifyCoercedScrutinee::expr::Bl>(e.v());
        _result = std::move(b);
      } else if (
              std::holds_alternative<LoopifyCoercedScrutinee::expr::Ite>(e.v())) {
        const auto &[c, t, f] =
            std::get<LoopifyCoercedScrutinee::expr::Ite>(e.v());
        _stack.emplace_back(_after_first_eval{t.get(), f.get()});
        _stack.emplace_back(_call{c.get()});
      } else {
        const auto &[n] =
            std::get<LoopifyCoercedScrutinee::expr::Iszero>(e.v());
        _stack.emplace_back(_after_eval{});
        _stack.emplace_back(_call{n.get()});
      }
    } else if (std::holds_alternative<_after_first_eval>(_popped)) {
      auto [t_ptr, f_ptr] = std::move(std::get<_after_first_eval>(_popped));
      _stack.pop_back();
      const LoopifyCoercedScrutinee::expr &t = *t_ptr;
      const LoopifyCoercedScrutinee::expr &f = *f_ptr;
      if (crane::any_cast<bool>(std::move(_result))) {
        _stack.emplace_back(_call{&t});
      } else {
        _stack.emplace_back(_call{&f});
      }
    } else {
      _stack.pop_back();
      _result = crane::any_cast<uint64_t>(std::move(_result)) == UINT64_C(0);
    }
  }
  return _result;
}

LoopifyCoercedScrutinee::expr LoopifyCoercedScrutinee::nest(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyCoercedScrutinee::expr> _root{};
  std::shared_ptr<LoopifyCoercedScrutinee::expr> *_write = nullptr;
  while (n != 0) {
    uint64_t m = n - 1;
    auto _cell = LoopifyCoercedScrutinee::expr::Ite(
        std::make_shared<LoopifyCoercedScrutinee::expr>(
            expr::iszero(expr::lit(m + 1))),
        std::make_shared<LoopifyCoercedScrutinee::expr>(expr::lit(UINT64_C(1))),
        nullptr);
    LoopifyCoercedScrutinee::expr &_node =
        _write ? *(*_write = std::make_shared<LoopifyCoercedScrutinee::expr>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyCoercedScrutinee::expr::Ite>(_node.v_mut()).a2;
    n = m;
    continue;
  }
  auto _value = expr::lit(UINT64_C(7));
  (_write ? *(*_write = std::make_shared<LoopifyCoercedScrutinee::expr>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
