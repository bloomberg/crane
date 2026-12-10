#include "loopify_advanced_patterns.h"

uint64_t LoopifyAdvancedPatterns::len_impl(const List<uint64_t> &l) {
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[_, xs] = *c;
    ++_pending;
    cur_l = xs.get();
  }
  return _pending;
}

List<uint64_t> LoopifyAdvancedPatterns::as_guard(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (3 < len_impl(*cur_l)) {
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    }
    cur_l = xs.get();
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifyAdvancedPatterns::multi_guard(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_multi_guard {
    uint64_t x;
  };

  struct _after_multi_guard_in_false {};

  using _frame =
      std::variant<_call, _after_multi_guard, _after_multi_guard_in_false>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        if (10 < x) {
          _stack.emplace_back(_after_multi_guard{x});
        } else if (!(0 < x)) {
          _stack.emplace_back(_after_multi_guard_in_false{});
        }
        _stack.emplace_back(_call{xs.get()});
      }
    } else if (std::holds_alternative<_after_multi_guard>(_popped)) {
      auto [x] = std::move(std::get<_after_multi_guard>(_popped));
      _stack.pop_back();
      _result = x + _result;
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}

uint64_t LoopifyAdvancedPatterns::four_elem(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_four_elem {
    uint64_t a;
    uint64_t b;
    uint64_t c;
    uint64_t d;
  };

  using _frame = std::variant<_call, _after_four_elem>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[a, l0] = std::get<List<uint64_t>::Cons>(l.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(l0->v())) {
          _result = 1;
        } else {
          const auto &[b, l1] = std::get<List<uint64_t>::Cons>(l0->v());
          if (std::holds_alternative<List<uint64_t>::Nil>(l1->v())) {
            _result = 2;
          } else {
            const auto &[c, l2] = std::get<List<uint64_t>::Cons>(l1->v());
            if (std::holds_alternative<List<uint64_t>::Nil>(l2->v())) {
              _result = 3;
            } else {
              const auto &[d, rest] = std::get<List<uint64_t>::Cons>(l2->v());
              _stack.emplace_back(_after_four_elem{a, b, c, d});
              _stack.emplace_back(_call{rest.get()});
            }
          }
        }
      }
    } else {
      auto [a, b, c, d] = std::move(std::get<_after_four_elem>(_popped));
      _stack.pop_back();
      _result = a + b + c + d + _result;
    }
  }
  return _result;
}

uint64_t LoopifyAdvancedPatterns::nested_pattern(
    const List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> *l;
  };

  struct _after_nested_pattern {
    uint64_t c;
    uint64_t a;
    uint64_t b;
  };

  using _frame = std::variant<_call, _after_nested_pattern>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> &l =
          *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<
              List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Nil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[p, rest] = std::get<
            List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Cons>(
            l.v());
        const auto &[p0, c] = p;
        const auto &[a, b] = p0;
        _stack.emplace_back(_after_nested_pattern{c, a, b});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [c, a, b] = std::move(std::get<_after_nested_pattern>(_popped));
      _stack.pop_back();
      _result = a + b + c + _result;
    }
  }
  return _result;
}

uint64_t LoopifyAdvancedPatterns::guard_accum(uint64_t acc,
                                              const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (100 < x) {
      cur_l = xs.get();
      acc = acc * 2;
    } else if (50 < x) {
      cur_l = xs.get();
      acc = acc + x;
    } else if (0 < x) {
      cur_l = xs.get();
      ++acc;
    } else {
      cur_l = xs.get();
    }
  }
  return acc;
}

List<uint64_t> LoopifyAdvancedPatterns::cons_computed(uint64_t n,
                                                      const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    uint64_t next_n;
    if (0 < n) {
      next_n = crane::saturating_sub(n, UINT64_C(1));
    } else {
      next_n = n;
    }
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
    n = next_n;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifyAdvancedPatterns::extract_value(
    const LoopifyAdvancedPatterns::shape &s) {
  if (std::holds_alternative<LoopifyAdvancedPatterns::shape::Circle>(s.v())) {
    const auto &[x] = std::get<LoopifyAdvancedPatterns::shape::Circle>(s.v());
    return x;
  } else if (
          std::holds_alternative<LoopifyAdvancedPatterns::shape::Square>(s.v())) {
    const auto &[x] = std::get<LoopifyAdvancedPatterns::shape::Square>(s.v());
    return x;
  } else {
    const auto &[x] = std::get<LoopifyAdvancedPatterns::shape::Triangle>(s.v());
    return x;
  }
}

uint64_t LoopifyAdvancedPatterns::sum_shapes(
    const List<LoopifyAdvancedPatterns::shape> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyAdvancedPatterns::shape> *l;
  };

  struct _after_sum_shapes {
    LoopifyAdvancedPatterns::shape s;
  };

  using _frame = std::variant<_call, _after_sum_shapes>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyAdvancedPatterns::shape> &l =
          *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyAdvancedPatterns::shape>::Nil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[s, rest] =
            std::get<List<LoopifyAdvancedPatterns::shape>::Cons>(l.v());
        _stack.emplace_back(_after_sum_shapes{s});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [s] = std::move(std::get<_after_sum_shapes>(_popped));
      _stack.pop_back();
      _result = extract_value(s) + _result;
    }
  }
  return _result;
}

std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
LoopifyAdvancedPatterns::count_by_shape(
    const List<LoopifyAdvancedPatterns::shape> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyAdvancedPatterns::shape> *l;
  };

  struct _after_count_by_shape {
    LoopifyAdvancedPatterns::shape s;
  };

  using _frame = std::variant<_call, _after_count_by_shape>;
  std::pair<std::pair<uint64_t, uint64_t>, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyAdvancedPatterns::shape> &l =
          *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyAdvancedPatterns::shape>::Nil>(
              l.v())) {
        _result = std::make_pair(std::make_pair(UINT64_C(0), UINT64_C(0)),
                                 UINT64_C(0));
      } else {
        const auto &[s, rest] =
            std::get<List<LoopifyAdvancedPatterns::shape>::Cons>(l.v());
        _stack.emplace_back(_after_count_by_shape{s});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [s] = std::move(std::get<_after_count_by_shape>(_popped));
      _stack.pop_back();
      auto [p, triangles] = std::move(_result);
      const auto &[circles, squares] = p;
      if (std::holds_alternative<LoopifyAdvancedPatterns::shape::Circle>(s.v())) {
        _result =
            std::make_pair(std::make_pair(circles + 1, squares), triangles);
      } else if (
          std::holds_alternative<LoopifyAdvancedPatterns::shape::Square>(s.v())) {
        _result =
            std::make_pair(std::make_pair(circles, squares + 1), triangles);
      } else {
        _result =
            std::make_pair(std::make_pair(circles, squares), triangles + 1);
      }
    }
  }
  return _result;
}

List<uint64_t> LoopifyAdvancedPatterns::replace_at(uint64_t idx, uint64_t value,
                                                   const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
    if (idx == 0) {
      auto _value = List<uint64_t>::cons(value, crane::shared_child(xs));
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_l = xs.get();
    idx = crane::saturating_sub(idx, UINT64_C(1));
  }
  return std::move(*_root);
}
