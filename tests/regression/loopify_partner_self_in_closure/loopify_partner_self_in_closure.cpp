#include "loopify_partner_self_in_closure.h"

uint64_t
LoopifyPartnerSelfInClosure::sum_e(const LoopifyPartnerSelfInClosure::e &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPartnerSelfInClosure::e *x;
  };

  struct _after_sum_e {};

  using _frame = std::variant<_call, _after_sum_e>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPartnerSelfInClosure::e &x = *std::get<_call>(_popped).x;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPartnerSelfInClosure::e::Leaf>(x.v())) {
        const auto &[n] = std::get<LoopifyPartnerSelfInClosure::e::Leaf>(x.v());
        _result = std::move(n);
      } else {
        const auto &[m] = std::get<LoopifyPartnerSelfInClosure::e::Meta>(x.v());
        if (std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNil>(
                m->v())) {
          _result = 1;
        } else if (
            std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNode>(
                m->v())) {
          const auto &[l] =
              std::get<LoopifyPartnerSelfInClosure::md::MNode>(m->v());
          uint64_t _tmp3;
          auto fold_left = [&](const List<LoopifyPartnerSelfInClosure::md> &l0,
                               uint64_t a0) -> uint64_t {
            const List<LoopifyPartnerSelfInClosure::md> *cur_l0 = &l0;
            while (const auto *c =
                       std::get_if<List<LoopifyPartnerSelfInClosure::md>::Cons>(
                           &cur_l0->v())) {
              const auto &[b, l1] = *c;
              a0 = a0 + sum_md(b);
              cur_l0 = l1.get();
            }
            return a0;
          };
          _tmp3 = fold_left(*l, UINT64_C(0));
          _result = 1 + _tmp3;
        } else {
          const auto &[x0] =
              std::get<LoopifyPartnerSelfInClosure::md::MConst>(m->v());
          _stack.emplace_back(_after_sum_e{});
          _stack.emplace_back(_call{x0.get()});
        }
      }
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}

uint64_t
LoopifyPartnerSelfInClosure::sum_md(const LoopifyPartnerSelfInClosure::md &m) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPartnerSelfInClosure::md *m;
  };

  struct _call_fold_left {
    uint64_t a0;
    const List<LoopifyPartnerSelfInClosure::md> *l0;
  };

  struct _after_sum_md {};

  struct _after_first_sum_md {
    uint64_t a0;
    const List<LoopifyPartnerSelfInClosure::md> *l1;
  };

  using _frame =
      std::variant<_call, _call_fold_left, _after_sum_md, _after_first_sum_md>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPartnerSelfInClosure::md &m = *std::get<_call>(_popped).m;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNil>(m.v())) {
        _result = 0;
      } else if (
          std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNode>(m.v())) {
        const auto &[l] =
            std::get<LoopifyPartnerSelfInClosure::md::MNode>(m.v());
        _stack.emplace_back(_call_fold_left{UINT64_C(0), l.get()});
      } else {
        const auto &[x] =
            std::get<LoopifyPartnerSelfInClosure::md::MConst>(m.v());
        if (std::holds_alternative<LoopifyPartnerSelfInClosure::e::Leaf>(x->v())) {
          const auto &[n] =
              std::get<LoopifyPartnerSelfInClosure::e::Leaf>(x->v());
          _result = std::move(n);
        } else {
          const auto &[m0] =
              std::get<LoopifyPartnerSelfInClosure::e::Meta>(x->v());
          _stack.emplace_back(_after_sum_md{});
          _stack.emplace_back(_call{m0.get()});
        }
      }
    } else if (std::holds_alternative<_call_fold_left>(_popped)) {
      const List<LoopifyPartnerSelfInClosure::md> &l0 =
          *std::get<_call_fold_left>(_popped).l0;
      auto [a0, _] = std::move(std::get<_call_fold_left>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyPartnerSelfInClosure::md>::Nil>(
              l0.v())) {
        _result = a0;
      } else {
        const auto &[b, l1] =
            std::get<List<LoopifyPartnerSelfInClosure::md>::Cons>(l0.v());
        _stack.emplace_back(_after_first_sum_md{a0, l1.get()});
        _stack.emplace_back(_call{&b});
      }
    } else if (std::holds_alternative<_after_sum_md>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else {
      const List<LoopifyPartnerSelfInClosure::md> &l1 =
          *std::get<_after_first_sum_md>(_popped).l1;
      auto [a0, _] = std::move(std::get<_after_first_sum_md>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_fold_left{a0 + _result, &l1});
    }
  }
  return _result;
}

bool LoopifyPartnerSelfInClosure::check() {
  return sum_e(e::meta(md::mnode(List<LoopifyPartnerSelfInClosure::md>::of(
      {md::mconst(e::leaf(2)), md::mconst(e::meta(md::mconst(e::leaf(3)))),
       md::mnil()})))) ==
         7;
}
