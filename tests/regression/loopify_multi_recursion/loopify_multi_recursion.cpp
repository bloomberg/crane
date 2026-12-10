#include "loopify_multi_recursion.h"

uint64_t LoopifyMultiRecursion::mixed_arith_fuel(uint64_t fuel, uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_mixed_arith_fuel {
    uint64_t n;
    uint64_t fuel_;
  };

  struct _after_second_mixed_arith_fuel {
    uint64_t n;
    uint64_t fuel_;
    uint64_t mixed_arith_fuel_result;
  };

  struct _after_third_mixed_arith_fuel {
    uint64_t mixed_arith_fuel_result_0;
    uint64_t mixed_arith_fuel_result_1;
  };

  using _frame = std::variant<_call, _after_first_mixed_arith_fuel,
                              _after_second_mixed_arith_fuel,
                              _after_third_mixed_arith_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 1;
      } else {
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = 1;
        } else if (n == UINT64_C(1)) {
          _result = 1;
        } else if (n == UINT64_C(2)) {
          _result = 1;
        } else {
          _stack.emplace_back(_after_first_mixed_arith_fuel{n, fuel_});
          _stack.emplace_back(
              _call{crane::saturating_sub<uint64_t>(n, 1), fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_mixed_arith_fuel>(_popped)) {
      auto [n, fuel_] =
          std::move(std::get<_after_first_mixed_arith_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_mixed_arith_fuel{n, fuel_, _result});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 2), fuel_});
    } else if (std::holds_alternative<_after_second_mixed_arith_fuel>(_popped)) {
      auto [n, fuel_, mixed_arith_fuel_result] =
          std::move(std::get<_after_second_mixed_arith_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_third_mixed_arith_fuel{mixed_arith_fuel_result, _result});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 3), fuel_});
    } else {
      auto [mixed_arith_fuel_result_0, mixed_arith_fuel_result_1] =
          std::move(std::get<_after_third_mixed_arith_fuel>(_popped));
      _stack.pop_back();
      _result = mixed_arith_fuel_result_0 * mixed_arith_fuel_result_1 + _result;
    }
  }
  return _result;
}

uint64_t LoopifyMultiRecursion::mixed_arith(uint64_t n) {
  return mixed_arith_fuel(n * 3, n);
}

bool LoopifyMultiRecursion::bool_or_chain_fuel(uint64_t fuel, uint64_t n,
                                               uint64_t target) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_bool_or_chain_fuel {
    uint64_t n;
    uint64_t fuel_;
  };

  struct _after_second_bool_or_chain_fuel {
    uint64_t n;
    bool bool_or_chain_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_bool_or_chain_fuel,
                              _after_second_bool_or_chain_fuel>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = false;
      } else {
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = false;
        } else {
          _stack.emplace_back(_after_first_bool_or_chain_fuel{n, fuel_});
          _stack.emplace_back(
              _call{crane::saturating_sub<uint64_t>(n, 1), fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_bool_or_chain_fuel>(_popped)) {
      auto [n, fuel_] =
          std::move(std::get<_after_first_bool_or_chain_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_bool_or_chain_fuel{n, _result});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 2), fuel_});
    } else {
      auto [n, bool_or_chain_fuel_result] =
          std::move(std::get<_after_second_bool_or_chain_fuel>(_popped));
      _stack.pop_back();
      _result = n == target || bool_or_chain_fuel_result || _result;
    }
  }
  return _result;
}

uint64_t LoopifyMultiRecursion::bool_or_chain(uint64_t n, uint64_t target) {
  if (bool_or_chain_fuel(n * 2, n, target)) {
    return 1;
  }
  return 0;
}

bool LoopifyMultiRecursion::bool_and_chain_fuel(uint64_t fuel, uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_bool_and_chain_fuel {
    uint64_t n;
    uint64_t fuel_;
  };

  struct _after_second_bool_and_chain_fuel {
    bool bool_and_chain_fuel_result;
  };

  using _frame = std::variant<_call, _after_first_bool_and_chain_fuel,
                              _after_second_bool_and_chain_fuel>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = true;
      } else {
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(2)) {
          _result = true;
        } else {
          _stack.emplace_back(_after_first_bool_and_chain_fuel{n, fuel_});
          _stack.emplace_back(
              _call{crane::saturating_sub<uint64_t>(n, 1), fuel_});
        }
      }
    } else if (
            std::holds_alternative<_after_first_bool_and_chain_fuel>(_popped)) {
      auto [n, fuel_] =
          std::move(std::get<_after_first_bool_and_chain_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_bool_and_chain_fuel{_result});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 2), fuel_});
    } else {
      auto [bool_and_chain_fuel_result] =
          std::move(std::get<_after_second_bool_and_chain_fuel>(_popped));
      _stack.pop_back();
      _result = bool_and_chain_fuel_result && _result;
    }
  }
  return _result;
}

uint64_t LoopifyMultiRecursion::bool_and_chain(uint64_t n) {
  if (bool_and_chain_fuel(n * 2, n)) {
    return 1;
  }
  return 0;
}

uint64_t LoopifyMultiRecursion::quad_count_leaves(
    const LoopifyMultiRecursion::quadtree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMultiRecursion::quadtree *t;
  };

  struct _after_first_quad_count_leaves {
    const LoopifyMultiRecursion::quadtree *ne;
    const LoopifyMultiRecursion::quadtree *sw;
    const LoopifyMultiRecursion::quadtree *se;
  };

  struct _after_second_quad_count_leaves {
    const LoopifyMultiRecursion::quadtree *sw;
    const LoopifyMultiRecursion::quadtree *se;
    uint64_t quad_count_leaves_nw;
  };

  struct _after_third_quad_count_leaves {
    const LoopifyMultiRecursion::quadtree *se;
    uint64_t quad_count_leaves_nw;
    uint64_t quad_count_leaves_ne;
  };

  struct _after_fourth_quad_count_leaves {
    uint64_t quad_count_leaves_nw;
    uint64_t quad_count_leaves_ne;
    uint64_t quad_count_leaves_sw;
  };

  using _frame = std::variant<
      _call, _after_first_quad_count_leaves, _after_second_quad_count_leaves,
      _after_third_quad_count_leaves, _after_fourth_quad_count_leaves>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMultiRecursion::quadtree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMultiRecursion::quadtree::QLeaf>(t.v())) {
        _result = 1;
      } else {
        const auto &[nw, ne, sw, se] =
            std::get<LoopifyMultiRecursion::quadtree::QQuad>(t.v());
        _stack.emplace_back(
            _after_first_quad_count_leaves{ne.get(), sw.get(), se.get()});
        _stack.emplace_back(_call{nw.get()});
      }
    } else if (std::holds_alternative<_after_first_quad_count_leaves>(_popped)) {
      const LoopifyMultiRecursion::quadtree &ne =
          *std::get<_after_first_quad_count_leaves>(_popped).ne;
      const LoopifyMultiRecursion::quadtree &sw =
          *std::get<_after_first_quad_count_leaves>(_popped).sw;
      const LoopifyMultiRecursion::quadtree &se =
          *std::get<_after_first_quad_count_leaves>(_popped).se;
      _stack.pop_back();
      _stack.emplace_back(_after_second_quad_count_leaves{&sw, &se, _result});
      _stack.emplace_back(_call{&ne});
    } else if (std::holds_alternative<_after_second_quad_count_leaves>(_popped)) {
      const LoopifyMultiRecursion::quadtree &sw =
          *std::get<_after_second_quad_count_leaves>(_popped).sw;
      const LoopifyMultiRecursion::quadtree &se =
          *std::get<_after_second_quad_count_leaves>(_popped).se;
      auto [_, _, quad_count_leaves_nw] =
          std::move(std::get<_after_second_quad_count_leaves>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_third_quad_count_leaves{&se, quad_count_leaves_nw, _result});
      _stack.emplace_back(_call{&sw});
    } else if (std::holds_alternative<_after_third_quad_count_leaves>(_popped)) {
      const LoopifyMultiRecursion::quadtree &se =
          *std::get<_after_third_quad_count_leaves>(_popped).se;
      auto [_, quad_count_leaves_nw, quad_count_leaves_ne] =
          std::move(std::get<_after_third_quad_count_leaves>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_fourth_quad_count_leaves{
          quad_count_leaves_nw, quad_count_leaves_ne, _result});
      _stack.emplace_back(_call{&se});
    } else {
      auto [quad_count_leaves_nw, quad_count_leaves_ne, quad_count_leaves_sw] =
          std::move(std::get<_after_fourth_quad_count_leaves>(_popped));
      _stack.pop_back();
      _result = quad_count_leaves_nw + quad_count_leaves_ne +
                quad_count_leaves_sw + _result;
    }
  }
  return _result;
}

uint64_t
LoopifyMultiRecursion::quad_depth(const LoopifyMultiRecursion::quadtree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMultiRecursion::quadtree *t;
  };

  struct _after_first_quad_depth {
    const LoopifyMultiRecursion::quadtree *ne;
    const LoopifyMultiRecursion::quadtree *sw;
    const LoopifyMultiRecursion::quadtree *se;
  };

  struct _after_second_quad_depth {
    const LoopifyMultiRecursion::quadtree *sw;
    const LoopifyMultiRecursion::quadtree *se;
    uint64_t quad_depth_nw;
  };

  struct _after_third_quad_depth {
    const LoopifyMultiRecursion::quadtree *se;
    uint64_t quad_depth_nw;
    uint64_t quad_depth_ne;
  };

  struct _after_fourth_quad_depth {
    uint64_t quad_depth_nw;
    uint64_t quad_depth_ne;
    uint64_t quad_depth_sw;
  };

  using _frame =
      std::variant<_call, _after_first_quad_depth, _after_second_quad_depth,
                   _after_third_quad_depth, _after_fourth_quad_depth>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMultiRecursion::quadtree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMultiRecursion::quadtree::QLeaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[nw, ne, sw, se] =
            std::get<LoopifyMultiRecursion::quadtree::QQuad>(t.v());
        _stack.emplace_back(
            _after_first_quad_depth{ne.get(), sw.get(), se.get()});
        _stack.emplace_back(_call{nw.get()});
      }
    } else if (std::holds_alternative<_after_first_quad_depth>(_popped)) {
      const LoopifyMultiRecursion::quadtree &ne =
          *std::get<_after_first_quad_depth>(_popped).ne;
      const LoopifyMultiRecursion::quadtree &sw =
          *std::get<_after_first_quad_depth>(_popped).sw;
      const LoopifyMultiRecursion::quadtree &se =
          *std::get<_after_first_quad_depth>(_popped).se;
      _stack.pop_back();
      _stack.emplace_back(_after_second_quad_depth{&sw, &se, _result});
      _stack.emplace_back(_call{&ne});
    } else if (std::holds_alternative<_after_second_quad_depth>(_popped)) {
      const LoopifyMultiRecursion::quadtree &sw =
          *std::get<_after_second_quad_depth>(_popped).sw;
      const LoopifyMultiRecursion::quadtree &se =
          *std::get<_after_second_quad_depth>(_popped).se;
      auto [_, _, quad_depth_nw] =
          std::move(std::get<_after_second_quad_depth>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_third_quad_depth{&se, quad_depth_nw, _result});
      _stack.emplace_back(_call{&sw});
    } else if (std::holds_alternative<_after_third_quad_depth>(_popped)) {
      const LoopifyMultiRecursion::quadtree &se =
          *std::get<_after_third_quad_depth>(_popped).se;
      auto [_, quad_depth_nw, quad_depth_ne] =
          std::move(std::get<_after_third_quad_depth>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_fourth_quad_depth{quad_depth_nw, quad_depth_ne, _result});
      _stack.emplace_back(_call{&se});
    } else {
      auto [quad_depth_nw, quad_depth_ne, quad_depth_sw] =
          std::move(std::get<_after_fourth_quad_depth>(_popped));
      _stack.pop_back();
      _result = UINT64_C(1) + std::max(std::max(quad_depth_nw, quad_depth_ne),
                                       std::max(quad_depth_sw, _result));
    }
  }
  return _result;
}

uint64_t LoopifyMultiRecursion::hofstadter_q_fuel(uint64_t fuel, uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_hofstadter_q_fuel {
    uint64_t n;
    uint64_t fuel_;
  };

  struct _after_second_hofstadter_q_fuel {
    uint64_t n;
    uint64_t fuel_;
    uint64_t hofstadter_q_fuel_result;
  };

  struct _after_third_hofstadter_q_fuel {
    uint64_t n;
    uint64_t fuel_;
    uint64_t hofstadter_q_fuel_result;
  };

  struct _after_fourth_hofstadter_q_fuel {
    uint64_t hofstadter_q_fuel_result;
  };

  using _frame = std::variant<
      _call, _after_first_hofstadter_q_fuel, _after_second_hofstadter_q_fuel,
      _after_third_hofstadter_q_fuel, _after_fourth_hofstadter_q_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 1;
      } else {
        uint64_t fuel_ = fuel - 1;
        if (n <= UINT64_C(0)) {
          _result = 0;
        } else if (n == UINT64_C(1)) {
          _result = 1;
        } else if (n == UINT64_C(2)) {
          _result = 1;
        } else {
          _stack.emplace_back(_after_first_hofstadter_q_fuel{n, fuel_});
          _stack.emplace_back(
              _call{crane::saturating_sub<uint64_t>(n, 1), fuel_});
        }
      }
    } else if (std::holds_alternative<_after_first_hofstadter_q_fuel>(_popped)) {
      auto [n, fuel_] =
          std::move(std::get<_after_first_hofstadter_q_fuel>(_popped));
      _stack.pop_back();
      uint64_t q1 = _result;
      _stack.emplace_back(_after_second_hofstadter_q_fuel{n, fuel_, q1});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, 2), fuel_});
    } else if (std::holds_alternative<_after_second_hofstadter_q_fuel>(_popped)) {
      auto [n, fuel_, q1] =
          std::move(std::get<_after_second_hofstadter_q_fuel>(_popped));
      _stack.pop_back();
      uint64_t q2 = _result;
      _stack.emplace_back(_after_third_hofstadter_q_fuel{n, fuel_, q2});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, q1), fuel_});
    } else if (std::holds_alternative<_after_third_hofstadter_q_fuel>(_popped)) {
      auto [n, fuel_, q2] =
          std::move(std::get<_after_third_hofstadter_q_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_fourth_hofstadter_q_fuel{_result});
      _stack.emplace_back(_call{crane::saturating_sub<uint64_t>(n, q2), fuel_});
    } else {
      auto [hofstadter_q_fuel_result] =
          std::move(std::get<_after_fourth_hofstadter_q_fuel>(_popped));
      _stack.pop_back();
      _result = hofstadter_q_fuel_result + _result;
    }
  }
  return _result;
}

uint64_t LoopifyMultiRecursion::hofstadter_q(uint64_t n) {
  return hofstadter_q_fuel(n * n + 1, n);
}
