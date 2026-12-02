#include "loopify_existential_recursive_call.h"

crane::obj LoopifyExistentialRecursiveCall::eval(
    const LoopifyExistentialRecursiveCall::expr &e) {
  // Explicit stack for the non-tail recursion of eval.
  struct _call {
    const LoopifyExistentialRecursiveCall::expr *e;
  };

  struct _after_eval {};

  struct _after_first_eval {
    const LoopifyExistentialRecursiveCall::expr *t;
    const LoopifyExistentialRecursiveCall::expr *f;
  };

  struct _after_first_eval_in_PairE {
    const LoopifyExistentialRecursiveCall::expr *y;
  };

  struct _after_second_eval {
    crane::obj eval_x;
  };

  struct _after_eval_in_FstE {};

  using _frame = std::variant<_call, _after_eval, _after_first_eval,
                              _after_first_eval_in_PairE, _after_second_eval,
                              _after_eval_in_FstE>;
  crane::obj _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [e_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyExistentialRecursiveCall::expr &e = *e_ptr;
      if (std::holds_alternative<LoopifyExistentialRecursiveCall::expr::Lit>(
              e.v())) {
        const auto &[n] =
            std::get<LoopifyExistentialRecursiveCall::expr::Lit>(e.v());
        _result = std::move(n);
      } else if (
          std::holds_alternative<LoopifyExistentialRecursiveCall::expr::Bl>(
              e.v())) {
        const auto &[b] =
            std::get<LoopifyExistentialRecursiveCall::expr::Bl>(e.v());
        _result = std::move(b);
      } else if (
          std::holds_alternative<LoopifyExistentialRecursiveCall::expr::SuccE>(
              e.v())) {
        const auto &[x] =
            std::get<LoopifyExistentialRecursiveCall::expr::SuccE>(e.v());
        _stack.emplace_back(_after_eval{});
        _stack.emplace_back(_call{x.get()});
      } else if (
          std::holds_alternative<LoopifyExistentialRecursiveCall::expr::Ite>(
              e.v())) {
        const auto &[c, t, f] =
            std::get<LoopifyExistentialRecursiveCall::expr::Ite>(e.v());
        _stack.emplace_back(_after_first_eval{t.get(), f.get()});
        _stack.emplace_back(_call{c.get()});
      } else if (
          std::holds_alternative<LoopifyExistentialRecursiveCall::expr::PairE>(
              e.v())) {
        const auto &[x, y] =
            std::get<LoopifyExistentialRecursiveCall::expr::PairE>(e.v());
        _stack.emplace_back(_after_first_eval_in_PairE{y.get()});
        _stack.emplace_back(_call{x.get()});
      } else {
        const auto &[p] =
            std::get<LoopifyExistentialRecursiveCall::expr::FstE>(e.v());
        _stack.emplace_back(_after_eval_in_FstE{});
        _stack.emplace_back(_call{p.get()});
      }
    } else if (std::holds_alternative<_after_eval>(_popped)) {
      _stack.pop_back();
      _result = crane::any_cast<uint64_t>(std::move(_result)) + 1;
    } else if (std::holds_alternative<_after_first_eval>(_popped)) {
      auto [t_ptr, f_ptr] = std::move(std::get<_after_first_eval>(_popped));
      _stack.pop_back();
      const LoopifyExistentialRecursiveCall::expr &t = *t_ptr;
      const LoopifyExistentialRecursiveCall::expr &f = *f_ptr;
      if (crane::any_cast<bool>(std::move(_result))) {
        _stack.emplace_back(_call{&t});
      } else {
        _stack.emplace_back(_call{&f});
      }
    } else if (std::holds_alternative<_after_first_eval_in_PairE>(_popped)) {
      auto [y_ptr] = std::move(std::get<_after_first_eval_in_PairE>(_popped));
      _stack.pop_back();
      const LoopifyExistentialRecursiveCall::expr &y = *y_ptr;
      _stack.emplace_back(_after_second_eval{std::move(_result)});
      _stack.emplace_back(_call{&y});
    } else if (std::holds_alternative<_after_second_eval>(_popped)) {
      auto [eval_x] = std::move(std::get<_after_second_eval>(_popped));
      _stack.pop_back();
      _result = std::make_pair(crane::obj(std::move(eval_x)),
                               crane::obj(std::move(_result)));
    } else {
      _stack.pop_back();
      _result =
          crane::any_cast<std::pair<crane::obj, crane::obj>>(std::move(_result)).first;
    }
  }
  return _result;
}
