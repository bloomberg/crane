#include "loopify_nontail_pair.h"

std::pair<uint64_t, std::optional<std::pair<uint64_t, List<uint64_t>>>>
LoopifyNontailPair::classify(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return std::make_pair(UINT64_C(0),
                          std::optional<std::pair<uint64_t, List<uint64_t>>>());
  }
  const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
  return std::make_pair(x,
                        std::make_optional<std::pair<uint64_t, List<uint64_t>>>(
                            std::make_pair(x, *xs)));
}

std::pair<std::pair<uint64_t, List<uint64_t>>, List<uint64_t>>
LoopifyNontailPair::countdown(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<uint64_t> l;
  };

  struct _after_countdown {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_countdown>;
  std::pair<std::pair<uint64_t, List<uint64_t>>, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      auto [_, o] = classify(l);
      if (o.has_value()) {
        const std::pair<uint64_t, List<uint64_t>> &p = *o;
        const auto &[x, xs] = p;
        _stack.emplace_back(_after_countdown{x});
        _stack.emplace_back(_call{xs});
      } else {
        _result = std::make_pair(
            std::make_pair(UINT64_C(0), List<uint64_t>::nil()), std::move(l));
      }
    } else {
      auto [x] = std::move(std::get<_after_countdown>(_popped));
      _stack.pop_back();
      auto [p0, rest] = std::move(_result);
      auto [cnt, acc] = std::move(p0);
      _result = std::make_pair(
          std::make_pair(cnt + 1, List<uint64_t>::cons(x, std::move(acc))),
          std::move(rest));
    }
  }
  return _result;
}

std::pair<std::pair<uint64_t, List<uint64_t>>, List<uint64_t>>
LoopifyNontailPair::countdown_top(const List<uint64_t> &ha) {
  return countdown(ha);
}

uint64_t LoopifyNontailPair::run_count(const List<uint64_t> &l) {
  return countdown_top(l).first.first;
}
