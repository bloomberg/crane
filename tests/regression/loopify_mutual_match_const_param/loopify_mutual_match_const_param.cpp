#include "loopify_mutual_match_const_param.h"

uint64_t
LoopifyMutualMatchConstParam::oa(const LoopifyMutualMatchConstParam::a &t0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyMutualMatchConstParam::a t0;
  };

  struct _call_fold_left {
    uint64_t a0;
    List<LoopifyMutualMatchConstParam::a> l0;
  };

  struct _after_fold_left {};

  struct _after_first_oa {
    uint64_t a0;
    std::shared_ptr<List<LoopifyMutualMatchConstParam::a>> l1;
  };

  using _frame =
      std::variant<_call, _call_fold_left, _after_fold_left, _after_first_oa>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t0});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t0] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const auto &[o] = std::get<LoopifyMutualMatchConstParam::a::A1>(t0.v());
      if ((*o).has_value()) {
        const LoopifyMutualMatchConstParam::b &w = **o;
        if (std::holds_alternative<LoopifyMutualMatchConstParam::b::B0>(w.v())) {
          const auto &[l] =
              std::get<LoopifyMutualMatchConstParam::b::B0>(w.v());
          _stack.emplace_back(_after_fold_left{});
          _stack.emplace_back(_call_fold_left{UINT64_C(1), *l});
        } else if (
            std::holds_alternative<LoopifyMutualMatchConstParam::b::B1>(w.v())) {
          const auto &[x, o0] =
              std::get<LoopifyMutualMatchConstParam::b::B1>(w.v());
          uint64_t _tmp5 = ob(*x);
          uint64_t _tmp4;
          if ((*o0).has_value()) {
            const LoopifyMutualMatchConstParam::b &w0 = **o0;
            _tmp4 = ob(w0) + 1;
          } else {
            _tmp4 = 0;
          }
          _result = _tmp5 * 3 + _tmp4 + 1;
        } else {
          const auto &[p] =
              std::get<LoopifyMutualMatchConstParam::b::B2>(w.v());
          const auto &[n, z] = p;
          _result = n * 5 + (z ? UINT64_C(1) : UINT64_C(0)) + 1;
        }
      } else {
        _result = 0;
      }
    } else if (std::holds_alternative<_call_fold_left>(_popped)) {
      auto [a0, l0] = std::move(std::get<_call_fold_left>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyMutualMatchConstParam::a>::Nil>(
              l0.v())) {
        _result = a0;
      } else {
        const auto &[b0, l1] =
            std::get<List<LoopifyMutualMatchConstParam::a>::Cons>(l0.v());
        _stack.emplace_back(_after_first_oa{a0, l1});
        _stack.emplace_back(_call{b0});
      }
    } else if (std::holds_alternative<_after_fold_left>(_popped)) {
      _stack.pop_back();
      _result = 2 + _result + 1;
    } else {
      auto [a0, l1] = std::move(std::get<_after_first_oa>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_fold_left{a0 * UINT64_C(3) + _result, *l1});
    }
  }
  return _result;
}

uint64_t
LoopifyMutualMatchConstParam::ob(const LoopifyMutualMatchConstParam::b &t0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyMutualMatchConstParam::b t0;
  };

  struct _after_first_ob {
    std::shared_ptr<std::optional<LoopifyMutualMatchConstParam::b>> o;
  };

  struct _after_second_ob {
    uint64_t ob_x;
  };

  using _frame = std::variant<_call, _after_first_ob, _after_second_ob>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t0});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t0] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualMatchConstParam::b::B0>(
              t0.v_mut())) {
        auto &[l] = std::get<LoopifyMutualMatchConstParam::b::B0>(t0.v_mut());
        uint64_t _tmp2;
        auto fold_left = [&](const List<LoopifyMutualMatchConstParam::a> &l0,
                             uint64_t a0) -> uint64_t {
          const List<LoopifyMutualMatchConstParam::a> *cur_l0 = &l0;
          while (const auto *c =
                     std::get_if<List<LoopifyMutualMatchConstParam::a>::Cons>(
                         &cur_l0->v())) {
            const auto &[b0, l1] = *c;
            a0 = a0 * 3 + oa(b0);
            cur_l0 = l1.get();
          }
          return a0;
        };
        _tmp2 = fold_left(*l, UINT64_C(1));
        _result = 2 + _tmp2;
      } else if (std::holds_alternative<LoopifyMutualMatchConstParam::b::B1>(
                     t0.v_mut())) {
        auto &[x, o] =
            std::get<LoopifyMutualMatchConstParam::b::B1>(t0.v_mut());
        _stack.emplace_back(_after_first_ob{o});
        _stack.emplace_back(_call{*x});
      } else {
        auto &[p] = std::get<LoopifyMutualMatchConstParam::b::B2>(t0.v_mut());
        auto [n, z] = std::move(p);
        _result = n * 5 + (z ? UINT64_C(1) : UINT64_C(0));
      }
    } else if (std::holds_alternative<_after_first_ob>(_popped)) {
      auto [o] = std::move(std::get<_after_first_ob>(_popped));
      _stack.pop_back();
      uint64_t _tmp5 = _result;
      uint64_t _tmp4;
      if ((*o).has_value()) {
        const LoopifyMutualMatchConstParam::b &w = **o;
        _stack.emplace_back(_after_second_ob{_tmp5});
        _stack.emplace_back(_call{w});
      } else {
        _tmp4 = 0;
        _result = _tmp5 * 3 + _tmp4;
      }
    } else {
      auto [ob_x] = std::move(std::get<_after_second_ob>(_popped));
      _stack.pop_back();
      _result = ob_x * UINT64_C(3) + (_result + 1);
    }
  }
  return _result;
}
