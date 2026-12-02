#include "loopify_conditional_recursion.h"

std::pair<uint64_t, uint64_t>
LoopifyConditionalRecursion::cached_sum(std::optional<uint64_t> cache,
                                        const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of cached_sum.
  struct _call {
    const List<uint64_t> *l;
    std::optional<uint64_t> cache;
  };

  struct _after_cached_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_cached_sum>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, cache});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, cache] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
        std::pair<uint64_t, uint64_t> sub;
        if (cache.has_value()) {
          const uint64_t &v = *cache;
          sub = std::make_pair(v, UINT64_C(0));
          _result = std::make_pair(x + sub.first, sub.second + UINT64_C(1));
        } else {
          _stack.emplace_back(_after_cached_sum{x});
          _stack.emplace_back(_call{rest.get(), std::optional<uint64_t>()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_cached_sum>(_popped));
      _stack.pop_back();
      auto sub = std::move(_result);
      _result = std::make_pair(x + sub.first, sub.second + UINT64_C(1));
    }
  }
  return _result;
}

std::pair<uint64_t, List<uint64_t>>
LoopifyConditionalRecursion::find_or_recurse(uint64_t target,
                                             const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of find_or_recurse.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_find_or_recurse {};

  using _frame = std::variant<_call, _after_find_or_recurse>;
  std::pair<uint64_t, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), List<uint64_t>::nil());
      } else {
        const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
        std::pair<uint64_t, List<uint64_t>> sub;
        if (x == target) {
          sub = std::make_pair(x, *rest);
          _result =
              std::make_pair(sub.first + UINT64_C(1), std::move(sub.second));
        } else {
          _stack.emplace_back(_after_find_or_recurse{});
          _stack.emplace_back(_call{rest.get()});
        }
      }
    } else {
      _stack.pop_back();
      auto sub = std::move(_result);
      _result = std::make_pair(sub.first + UINT64_C(1), std::move(sub.second));
    }
  }
  return _result;
}

uint64_t
LoopifyConditionalRecursion::nested_cond(uint64_t threshold, uint64_t lo,
                                         uint64_t hi, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of nested_cond.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_nested_cond {};

  using _frame = std::variant<_call, _after_nested_cond>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
        std::pair<uint64_t, bool> sub;
        if (lo <= x) {
          if (x <= hi) {
            sub = std::make_pair(x, true);
            _result = sub.first + (sub.second ? UINT64_C(1) : UINT64_C(0));
          } else if (x <= threshold) {
            _stack.emplace_back(_after_nested_cond{});
            _stack.emplace_back(_call{rest.get()});
          } else {
            sub = std::make_pair(UINT64_C(0), true);
            _result = sub.first + (sub.second ? UINT64_C(1) : UINT64_C(0));
          }
        } else {
          sub = std::make_pair(UINT64_C(0), true);
          _result = sub.first + (sub.second ? UINT64_C(1) : UINT64_C(0));
        }
      }
    } else {
      _stack.pop_back();
      std::pair<uint64_t, bool> sub = std::make_pair(_result, false);
      _result = sub.first + (sub.second ? UINT64_C(1) : UINT64_C(0));
    }
  }
  return _result;
}

std::pair<uint64_t, std::optional<std::pair<uint64_t, uint64_t>>>
LoopifyConditionalRecursion::multi_return(
    std::optional<std::pair<uint64_t, uint64_t>> memo,
    const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of multi_return.
  struct _call {
    const List<uint64_t> *l;
    std::optional<std::pair<uint64_t, uint64_t>> memo;
  };

  struct _after_multi_return {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_multi_return>;
  std::pair<uint64_t, std::optional<std::pair<uint64_t, uint64_t>>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, memo});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr, memo] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result =
            std::make_pair(UINT64_C(0),
                           std::optional<std::pair<uint64_t, uint64_t>>());
      } else {
        const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
        std::pair<uint64_t, std::optional<std::pair<uint64_t, uint64_t>>> sub;
        if (memo.has_value()) {
          const std::pair<uint64_t, uint64_t> &p = *memo;
          sub = std::make_pair(
              UINT64_C(0),
              std::make_optional<std::pair<uint64_t, uint64_t>>(p));
          {
            uint64_t count = sub.first;
            std::optional<std::pair<uint64_t, uint64_t>> payload = sub.second;
            if (payload.has_value()) {
              const std::pair<uint64_t, uint64_t> &p = *payload;
              const auto &[a, b] = p;
              _result = std::make_pair(
                  count + 1, std::make_optional<std::pair<uint64_t, uint64_t>>(
                                 std::make_pair(a + x, b)));
            } else {
              _result = std::make_pair(
                  count + 1, std::optional<std::pair<uint64_t, uint64_t>>());
            }
          }
        } else {
          _stack.emplace_back(_after_multi_return{x});
          _stack.emplace_back(
              _call{rest.get(),
                    std::optional<std::pair<uint64_t, uint64_t>>()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_multi_return>(_popped));
      _stack.pop_back();
      auto sub = std::move(_result);
      uint64_t count = sub.first;
      std::optional<std::pair<uint64_t, uint64_t>> payload = sub.second;
      if (payload.has_value()) {
        const std::pair<uint64_t, uint64_t> &p = *payload;
        const auto &[a, b] = p;
        _result = std::make_pair(
            count + 1, std::make_optional<std::pair<uint64_t, uint64_t>>(
                           std::make_pair(a + x, b)));
      } else {
        _result =
            std::make_pair(count + 1,
                           std::optional<std::pair<uint64_t, uint64_t>>());
      }
    }
  }
  return _result;
}

std::pair<uint64_t, uint64_t>
LoopifyConditionalRecursion::accum_with_cache(uint64_t key,
                                              const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of accum_with_cache.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_accum_with_cache {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_accum_with_cache>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
        std::optional<uint64_t> cached;
        if (x == key) {
          cached = std::make_optional<uint64_t>(x * 2);
        } else {
          cached = std::optional<uint64_t>();
        }
        std::pair<uint64_t, uint64_t> sub;
        if (cached.has_value()) {
          const uint64_t &v = *cached;
          sub = std::make_pair(v, UINT64_C(0));
          _result = std::make_pair(sub.first + x, sub.second + UINT64_C(1));
        } else {
          _stack.emplace_back(_after_accum_with_cache{x});
          _stack.emplace_back(_call{rest.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_accum_with_cache>(_popped));
      _stack.pop_back();
      auto sub = std::move(_result);
      _result = std::make_pair(sub.first + x, sub.second + UINT64_C(1));
    }
  }
  return _result;
}
