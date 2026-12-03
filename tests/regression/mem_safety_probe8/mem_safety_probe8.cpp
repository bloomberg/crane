#include "mem_safety_probe8.h"

uint64_t MemSafetyProbe8::tree_sum_ext(uint64_t _x,
                                       const MemSafetyProbe8::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe8::tree *t;
    uint64_t _x;
  };

  struct _after_first_tree_sum_ext {
    uint64_t v;
    const MemSafetyProbe8::tree *r;
  };

  struct _after_second_tree_sum_ext {
    uint64_t v;
    uint64_t tree_sum_ext_result;
  };

  using _frame = std::variant<_call, _after_first_tree_sum_ext,
                              _after_second_tree_sum_ext>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t, _x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe8::tree &t = *std::get<_call>(_popped).t;
      auto [_, _x] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe8::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe8::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_sum_ext{v, r.get()});
        _stack.emplace_back(_call{l.get(), UINT64_C(0)});
      }
    } else if (std::holds_alternative<_after_first_tree_sum_ext>(_popped)) {
      const MemSafetyProbe8::tree &r =
          *std::get<_after_first_tree_sum_ext>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_tree_sum_ext>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tree_sum_ext{v, _result});
      _stack.emplace_back(_call{&r, UINT64_C(0)});
    } else {
      auto [v, tree_sum_ext_result] =
          std::move(std::get<_after_second_tree_sum_ext>(_popped));
      _stack.pop_back();
      _result = tree_sum_ext_result + v + _result;
    }
  }
  return _result;
}

uint64_t
MemSafetyProbe8::tree_weighted(uint64_t _x, const MemSafetyProbe8::tree &t,
                               uint64_t depth) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t depth;
    const MemSafetyProbe8::tree *t;
    uint64_t _x;
  };

  struct _after_first_tree_weighted {
    uint64_t depth;
    uint64_t v;
    const MemSafetyProbe8::tree *r;
  };

  struct _after_second_tree_weighted {
    uint64_t depth;
    uint64_t v;
    uint64_t tree_weighted_result;
  };

  using _frame = std::variant<_call, _after_first_tree_weighted,
                              _after_second_tree_weighted>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{depth, &t, _x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe8::tree &t = *std::get<_call>(_popped).t;
      auto [depth, _, _x] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe8::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe8::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_weighted{depth, v, r.get()});
        _stack.emplace_back(_call{UINT64_C(1) + depth, l.get(), UINT64_C(0)});
      }
    } else if (std::holds_alternative<_after_first_tree_weighted>(_popped)) {
      const MemSafetyProbe8::tree &r =
          *std::get<_after_first_tree_weighted>(_popped).r;
      auto [depth, v, _] =
          std::move(std::get<_after_first_tree_weighted>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tree_weighted{depth, v, _result});
      _stack.emplace_back(_call{UINT64_C(1) + depth, &r, UINT64_C(0)});
    } else {
      auto [depth, v, tree_weighted_result] =
          std::move(std::get<_after_second_tree_weighted>(_popped));
      _stack.pop_back();
      _result = tree_weighted_result + v * depth + _result;
    }
  }
  return _result;
}

MemSafetyProbe8::tree MemSafetyProbe8::make_left_spine(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe8::tree> _root{};
  std::shared_ptr<MemSafetyProbe8::tree> *_write = nullptr;
  while (n != 0) {
    auto _cell = MemSafetyProbe8::tree::Node(
        nullptr, n, std::make_shared<MemSafetyProbe8::tree>(tree::leaf()));
    MemSafetyProbe8::tree &_node =
        _write ? *(*_write = std::make_shared<MemSafetyProbe8::tree>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<MemSafetyProbe8::tree::Node>(_node.v_mut()).a0;
    --n;
  }
  auto _value = tree::leaf();
  (_write ? *(*_write =
                  std::make_shared<MemSafetyProbe8::tree>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t MemSafetyProbe8::tree_collect(uint64_t _x,
                                       const MemSafetyProbe8::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe8::tree *t;
    uint64_t _x;
  };

  struct _after_first_tree_collect {
    uint64_t v;
    const MemSafetyProbe8::tree *r;
  };

  struct _after_second_tree_collect {
    uint64_t v;
    uint64_t tree_collect_result;
  };

  using _frame = std::variant<_call, _after_first_tree_collect,
                              _after_second_tree_collect>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t, _x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe8::tree &t = *std::get<_call>(_popped).t;
      auto [_, _x] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe8::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe8::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_collect{v, r.get()});
        _stack.emplace_back(_call{l.get(), UINT64_C(0)});
      }
    } else if (std::holds_alternative<_after_first_tree_collect>(_popped)) {
      const MemSafetyProbe8::tree &r =
          *std::get<_after_first_tree_collect>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_tree_collect>(_popped));
      _stack.pop_back();
      uint64_t left = _result;
      _stack.emplace_back(_after_second_tree_collect{v, left});
      _stack.emplace_back(_call{&r, UINT64_C(0)});
    } else {
      auto [v, left] = std::move(std::get<_after_second_tree_collect>(_popped));
      _stack.pop_back();
      _result = left + v + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe8::tree_flatten(uint64_t _x,
                                       const MemSafetyProbe8::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe8::tree *t;
    uint64_t _x;
  };

  struct _after_first_tree_flatten {
    uint64_t v;
    const MemSafetyProbe8::tree *r;
  };

  struct _after_second_tree_flatten {
    uint64_t v;
    uint64_t tree_flatten_result;
  };

  using _frame = std::variant<_call, _after_first_tree_flatten,
                              _after_second_tree_flatten>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t, _x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe8::tree &t = *std::get<_call>(_popped).t;
      auto [_, _x] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe8::tree::Leaf>(t.v())) {
        _result = 1;
      } else {
        const auto &[l, v, r] = std::get<MemSafetyProbe8::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_flatten{v, r.get()});
        _stack.emplace_back(_call{l.get(), UINT64_C(0)});
      }
    } else if (std::holds_alternative<_after_first_tree_flatten>(_popped)) {
      const MemSafetyProbe8::tree &r =
          *std::get<_after_first_tree_flatten>(_popped).r;
      auto [v, _] = std::move(std::get<_after_first_tree_flatten>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_tree_flatten{v, _result});
      _stack.emplace_back(_call{&r, UINT64_C(0)});
    } else {
      auto [v, tree_flatten_result] =
          std::move(std::get<_after_second_tree_flatten>(_popped));
      _stack.pop_back();
      _result = tree_flatten_result * v * _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe8::tree_size_via_fold(const MemSafetyProbe8::tree &t) {
  uint64_t _x = 0;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe8::tree *t0;
    uint64_t _x;
  };

  struct _after_first_go {
    const MemSafetyProbe8::tree *r;
  };

  struct _after_second_go {
    uint64_t go_result;
  };

  using _frame = std::variant<_call, _after_first_go, _after_second_go>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t, _x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe8::tree &t = *std::get<_call>(_popped).t0;
      auto [_, _x] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe8::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, _, r] = std::get<MemSafetyProbe8::tree::Node>(t.v());
        _stack.emplace_back(_after_first_go{r.get()});
        _stack.emplace_back(_call{l.get(), UINT64_C(0)});
      }
    } else if (std::holds_alternative<_after_first_go>(_popped)) {
      const MemSafetyProbe8::tree &r = *std::get<_after_first_go>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_go{_result});
      _stack.emplace_back(_call{&r, UINT64_C(0)});
    } else {
      auto [go_result] = std::move(std::get<_after_second_go>(_popped));
      _stack.pop_back();
      _result = UINT64_C(1) + go_result + _result;
    }
  }
  return _result;
}
