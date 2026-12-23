#include "loopify_mutual_fold_resume_plan.h"

uint64_t
LoopifyMutualFoldResumePlan::oa(const LoopifyMutualFoldResumePlan::a &t0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualFoldResumePlan::a *t0;
  };

  struct _call_fold_left {
    uint64_t a0;
    const List<LoopifyMutualFoldResumePlan::a> *l0;
  };

  struct _after_first_oa {
    uint64_t a0;
    const List<LoopifyMutualFoldResumePlan::a> *l1;
  };

  using _frame = std::variant<_call, _call_fold_left, _after_first_oa>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t0});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualFoldResumePlan::a &t0 = *std::get<_call>(_popped).t0;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualFoldResumePlan::a::A0>(t0.v())) {
        const auto &[l] = std::get<LoopifyMutualFoldResumePlan::a::A0>(t0.v());
        uint64_t _tmp2;
        auto fold_left = [&](const List<LoopifyMutualFoldResumePlan::b> &l0,
                             uint64_t a0) -> uint64_t {
          const List<LoopifyMutualFoldResumePlan::b> *cur_l0 = &l0;
          while (const auto *c =
                     std::get_if<List<LoopifyMutualFoldResumePlan::b>::Cons>(
                         &cur_l0->v())) {
            const auto &[b0, l1] = *c;
            a0 = a0 * 3 + ob(b0);
            cur_l0 = l1.get();
          }
          return a0;
        };
        _tmp2 = fold_left(*l, UINT64_C(1));
        _result = 6 + _tmp2;
      } else {
        const auto &[l] = std::get<LoopifyMutualFoldResumePlan::a::A1>(t0.v());
        _stack.emplace_back(_call_fold_left{UINT64_C(1), l.get()});
      }
    } else if (std::holds_alternative<_call_fold_left>(_popped)) {
      const List<LoopifyMutualFoldResumePlan::a> &l0 =
          *std::get<_call_fold_left>(_popped).l0;
      auto [a0, _] = std::move(std::get<_call_fold_left>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyMutualFoldResumePlan::a>::Nil>(
              l0.v())) {
        _result = a0;
      } else {
        const auto &[b0, l1] =
            std::get<List<LoopifyMutualFoldResumePlan::a>::Cons>(l0.v());
        _stack.emplace_back(_after_first_oa{a0, l1.get()});
        _stack.emplace_back(_call{&b0});
      }
    } else {
      const List<LoopifyMutualFoldResumePlan::a> &l1 =
          *std::get<_after_first_oa>(_popped).l1;
      auto [a0, _] = std::move(std::get<_after_first_oa>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_fold_left{a0 * UINT64_C(3) + _result, &l1});
    }
  }
  return _result;
}

uint64_t
LoopifyMutualFoldResumePlan::ob(const LoopifyMutualFoldResumePlan::b &t0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualFoldResumePlan::b *t0;
  };

  struct _call_fold_left {
    uint64_t a0;
    const List<LoopifyMutualFoldResumePlan::b> *l1;
  };

  struct _after_fold_left {};

  struct _after_first_ob {
    uint64_t a0;
    const List<LoopifyMutualFoldResumePlan::b> *l2;
  };

  using _frame =
      std::variant<_call, _call_fold_left, _after_fold_left, _after_first_ob>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t0});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualFoldResumePlan::b &t0 = *std::get<_call>(_popped).t0;
      _stack.pop_back();
      const auto &[l] = std::get<LoopifyMutualFoldResumePlan::b::B1>(t0.v());
      if (std::holds_alternative<LoopifyMutualFoldResumePlan::a::A0>(l->v())) {
        const auto &[l0] = std::get<LoopifyMutualFoldResumePlan::a::A0>(l->v());
        _stack.emplace_back(_after_fold_left{});
        _stack.emplace_back(_call_fold_left{UINT64_C(1), l0.get()});
      } else {
        const auto &[l0] = std::get<LoopifyMutualFoldResumePlan::a::A1>(l->v());
        uint64_t _tmp5;
        auto fold_left = [&](const List<LoopifyMutualFoldResumePlan::a> &l1,
                             uint64_t a0) -> uint64_t {
          const List<LoopifyMutualFoldResumePlan::a> *cur_l1 = &l1;
          while (const auto *c =
                     std::get_if<List<LoopifyMutualFoldResumePlan::a>::Cons>(
                         &cur_l1->v())) {
            const auto &[b0, l2] = *c;
            a0 = a0 * 3 + oa(b0);
            cur_l1 = l2.get();
          }
          return a0;
        };
        _tmp5 = fold_left(*l0, UINT64_C(1));
        _result = _tmp5 + 1;
      }
    } else if (std::holds_alternative<_call_fold_left>(_popped)) {
      const List<LoopifyMutualFoldResumePlan::b> &l1 =
          *std::get<_call_fold_left>(_popped).l1;
      auto [a0, _] = std::move(std::get<_call_fold_left>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyMutualFoldResumePlan::b>::Nil>(
              l1.v())) {
        _result = a0;
      } else {
        const auto &[b0, l2] =
            std::get<List<LoopifyMutualFoldResumePlan::b>::Cons>(l1.v());
        _stack.emplace_back(_after_first_ob{a0, l2.get()});
        _stack.emplace_back(_call{&b0});
      }
    } else if (std::holds_alternative<_after_fold_left>(_popped)) {
      _stack.pop_back();
      _result = 6 + _result + 1;
    } else {
      const List<LoopifyMutualFoldResumePlan::b> &l2 =
          *std::get<_after_first_ob>(_popped).l2;
      auto [a0, _] = std::move(std::get<_after_first_ob>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_fold_left{a0 * UINT64_C(3) + _result, &l2});
    }
  }
  return _result;
}
