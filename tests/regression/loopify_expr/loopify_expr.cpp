#include "loopify_expr.h"

uint64_t LoopifyExpr::sum_shapes(const List<LoopifyExpr::shape> &l) {
  // Explicit stack for the non-tail recursion of sum_shapes.
  struct _call {
    const List<LoopifyExpr::shape> *l;
  };

  struct _after_sum_shapes {
    uint64_t val;
  };

  using _frame = std::variant<_call, _after_sum_shapes>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<LoopifyExpr::shape> &l = *l_ptr;
      if (std::holds_alternative<List<LoopifyExpr::shape>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[s, rest] = std::get<List<LoopifyExpr::shape>::Cons>(l.v());
        uint64_t val = [&]() {
          if (std::holds_alternative<LoopifyExpr::shape::Circle>(s.v())) {
            const auto &[x] = std::get<LoopifyExpr::shape::Circle>(s.v());
            return x;
          } else if (std::holds_alternative<LoopifyExpr::shape::Square>(s.v())) {
            const auto &[x] = std::get<LoopifyExpr::shape::Square>(s.v());
            return x;
          } else {
            const auto &[x] = std::get<LoopifyExpr::shape::Triangle>(s.v());
            return x;
          }
        }();
        _stack.emplace_back(_after_sum_shapes{val});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [val] = std::move(std::get<_after_sum_shapes>(_popped));
      _stack.pop_back();
      _result = val + _result;
    }
  }
  return _result;
}

std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
LoopifyExpr::count_by_shape(const List<LoopifyExpr::shape> &l) {
  // Explicit stack for the non-tail recursion of count_by_shape.
  struct _call {
    const List<LoopifyExpr::shape> *l;
  };

  struct _after_count_by_shape {
    LoopifyExpr::shape s;
  };

  using _frame = std::variant<_call, _after_count_by_shape>;
  std::pair<std::pair<uint64_t, uint64_t>, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<LoopifyExpr::shape> &l = *l_ptr;
      if (std::holds_alternative<List<LoopifyExpr::shape>::Nil>(l.v())) {
        _result = std::make_pair(std::make_pair(UINT64_C(0), UINT64_C(0)),
                                 UINT64_C(0));
      } else {
        const auto &[s, rest] = std::get<List<LoopifyExpr::shape>::Cons>(l.v());
        _stack.emplace_back(_after_count_by_shape{s});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [s] = std::move(std::get<_after_count_by_shape>(_popped));
      _stack.pop_back();
      auto [p, t] = std::move(_result);
      const auto &[c, sq] = p;
      if (std::holds_alternative<LoopifyExpr::shape::Circle>(s.v_mut())) {
        _result = std::make_pair(std::make_pair(c + 1, sq), t);
      } else if (std::holds_alternative<LoopifyExpr::shape::Square>(s.v_mut())) {
        _result = std::make_pair(std::make_pair(c, sq + 1), t);
      } else {
        _result = std::make_pair(std::make_pair(c, sq), t + 1);
      }
    }
  }
  return _result;
}
