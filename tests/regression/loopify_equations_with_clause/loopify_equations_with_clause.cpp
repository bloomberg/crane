#include "loopify_equations_with_clause.h"

uint64_t LoopifyEquationsWithClause::zeros(const List<uint64_t> &x) {
  std::size_t _pending = 0;
  const List<uint64_t> *cur_x = &x;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_x->v())) {
    const auto &[n, l] = *c;
    if (n == 0) {
      ++_pending;
    }
    cur_x = l.get();
  }
  return _pending;
}

uint64_t
LoopifyEquationsWithClause::zeros_unfold_clause_2(uint64_t, bool refine,
                                                  const List<uint64_t> &xs) {
  if (refine) {
    return zeros(xs) + 1;
  }
  return zeros(xs);
}

uint64_t LoopifyEquationsWithClause::zeros_unfold(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  }
  const auto &[n, l0] = std::get<List<uint64_t>::Cons>(l.v());
  return zeros_unfold_clause_2(n, n == 0, *l0);
}

LoopifyEquationsWithClause::zeros_graph
LoopifyEquationsWithClause::zeros_graph_correct(const List<uint64_t> &x) {
  if (std::holds_alternative<List<uint64_t>::Nil>(x.v())) {
    return zeros_graph::zeros_graph_equation_1();
  }
  const auto &[n, l] = std::get<List<uint64_t>::Cons>(x.v());
  return zeros_graph::zeros_graph_refinement_2(n, *l, [&]() {
    bool refine = n == 0;
    return refine
        ? zeros_clause_2_graph::zeros_clause_2_graph_equation_1(
              n, *l, zeros_graph_correct(*l))
        : zeros_clause_2_graph::zeros_clause_2_graph_equation_2(
              n, *l, zeros_graph_correct(*l));
  }());
}

uint64_t LoopifyEquationsWithClause::plain(const List<uint64_t> &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *x;
  };

  struct _after_plain {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_plain>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &x = *std::get<_call>(_popped).x;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(x.v())) {
        _result = 0;
      } else {
        const auto &[n, l] = std::get<List<uint64_t>::Cons>(x.v());
        _stack.emplace_back(_after_plain{n});
        _stack.emplace_back(_call{l.get()});
      }
    } else {
      auto [n] = std::move(std::get<_after_plain>(_popped));
      _stack.pop_back();
      _result = n + _result;
    }
  }
  return _result;
}

uint64_t LoopifyEquationsWithClause::plain_unfold(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  }
  const auto &[n, l0] = std::get<List<uint64_t>::Cons>(l.v());
  return n + plain(*l0);
}

LoopifyEquationsWithClause::plain_graph
LoopifyEquationsWithClause::plain_graph_correct(const List<uint64_t> &x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyEquationsWithClause::plain_graph> _root{};
  std::shared_ptr<LoopifyEquationsWithClause::plain_graph> *_write = nullptr;
  const List<uint64_t> *cur_x = &x;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_x->v())) {
    const auto &[n, l] = *c;
    auto _cell = LoopifyEquationsWithClause::plain_graph::Plain_graph_equation_2(
        n, *l, nullptr);
    LoopifyEquationsWithClause::plain_graph &_node = _write
        ? *(*_write = std::make_shared<LoopifyEquationsWithClause::plain_graph>(
                std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<
            LoopifyEquationsWithClause::plain_graph::Plain_graph_equation_2>(
            _node.v_mut())
            .hind;
    cur_x = l.get();
  }
  auto _value = plain_graph::plain_graph_equation_1();
  (_write ? *(*_write =
                  std::make_shared<LoopifyEquationsWithClause::plain_graph>(
                      std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
