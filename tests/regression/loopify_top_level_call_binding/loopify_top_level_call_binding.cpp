#include "loopify_top_level_call_binding.h"

uint64_t
LoopifyTopLevelCallBinding::key(const LoopifyTopLevelCallBinding::cell &c) {
  const auto &[key0, _] =
      std::get<LoopifyTopLevelCallBinding::cell::MkCell>(c.v());
  return key0;
}

List<LoopifyTopLevelCallBinding::cell>
LoopifyTopLevelCallBinding::kids(const LoopifyTopLevelCallBinding::cell &c) {
  const auto &[_, kids0] =
      std::get<LoopifyTopLevelCallBinding::cell::MkCell>(c.v());
  return *kids0;
}

uint64_t
LoopifyTopLevelCallBinding::csum(const LoopifyTopLevelCallBinding::cell &c) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyTopLevelCallBinding::cell c;
  };

  struct _call_go {
    List<LoopifyTopLevelCallBinding::cell> l;
  };

  struct _after_go {
    LoopifyTopLevelCallBinding::cell c;
  };

  struct _after_first_csum {
    std::shared_ptr<List<LoopifyTopLevelCallBinding::cell>> r;
  };

  struct _after_second_go {
    uint64_t csum_x;
  };

  using _frame = std::variant<_call, _call_go, _after_go, _after_first_csum,
                              _after_second_go>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{c});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [c] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_go{c});
      _stack.emplace_back(_call_go{kids(c)});
    } else if (std::holds_alternative<_call_go>(_popped)) {
      auto [l] = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyTopLevelCallBinding::cell>::Nil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, r] =
            std::get<List<LoopifyTopLevelCallBinding::cell>::Cons>(l.v());
        _stack.emplace_back(_after_first_csum{r});
        _stack.emplace_back(_call{x});
      }
    } else if (std::holds_alternative<_after_go>(_popped)) {
      auto [c] = std::move(std::get<_after_go>(_popped));
      _stack.pop_back();
      _result = key(c) + _result;
    } else if (std::holds_alternative<_after_first_csum>(_popped)) {
      auto [r] = std::move(std::get<_after_first_csum>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_go{_result});
      _stack.emplace_back(_call_go{*r});
    } else {
      auto [csum_x] = std::move(std::get<_after_second_go>(_popped));
      _stack.pop_back();
      _result = csum_x + _result;
    }
  }
  return _result;
}

LoopifyTopLevelCallBinding::cell LoopifyTopLevelCallBinding::chain(uint64_t n,
                                                                   uint64_t k) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_chain {};

  using _frame = std::variant<_call, _after_chain>;
  LoopifyTopLevelCallBinding::cell _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result =
            cell::mkcell(k, List<LoopifyTopLevelCallBinding::cell>::nil());
      } else {
        uint64_t m = n - 1;
        _stack.emplace_back(_after_chain{});
        _stack.emplace_back(_call{m});
      }
    } else {
      _stack.pop_back();
      _result =
          cell::mkcell(k, List<LoopifyTopLevelCallBinding::cell>::cons(
                              std::move(_result),
                              List<LoopifyTopLevelCallBinding::cell>::nil()));
    }
  }
  return _result;
}
