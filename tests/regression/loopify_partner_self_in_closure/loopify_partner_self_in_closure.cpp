#include "loopify_partner_self_in_closure.h"

uint64_t
LoopifyPartnerSelfInClosure::sum_e(const LoopifyPartnerSelfInClosure::e &x) {
  // Explicit stack for the non-tail recursion of sum_e.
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
      auto [x_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyPartnerSelfInClosure::e &x = *x_ptr;
      if (std::holds_alternative<LoopifyPartnerSelfInClosure::e::Leaf>(x.v())) {
        const auto &[n] = std::get<LoopifyPartnerSelfInClosure::e::Leaf>(x.v());
        _result = std::move(n);
      } else {
        const auto &[m] = std::get<LoopifyPartnerSelfInClosure::e::Meta>(x.v());
        const LoopifyPartnerSelfInClosure::md &m_value = *m;
        if (std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNil>(
                m_value.v())) {
          _result = 1;
        } else if (
            std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNode>(
                m_value.v())) {
          const auto &[l] =
              std::get<LoopifyPartnerSelfInClosure::md::MNode>(m_value.v());
          const List<LoopifyPartnerSelfInClosure::md> &l_value = *l;
          _result =
              UINT64_C(1) +
              l_value.template fold_left<uint64_t>(
                  [](uint64_t acc, const LoopifyPartnerSelfInClosure::md &m0) {
                    return acc + sum_md(m0);
                  },
                  UINT64_C(0));
        } else {
          const auto &[x0] =
              std::get<LoopifyPartnerSelfInClosure::md::MConst>(m_value.v());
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
  // Explicit stack for the non-tail recursion of sum_md.
  struct _call {
    const LoopifyPartnerSelfInClosure::md *m;
  };

  struct _after_sum_md {};

  using _frame = std::variant<_call, _after_sum_md>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [m_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyPartnerSelfInClosure::md &m = *m_ptr;
      if (std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNil>(m.v())) {
        _result = 0;
      } else if (
          std::holds_alternative<LoopifyPartnerSelfInClosure::md::MNode>(m.v())) {
        const auto &[l] =
            std::get<LoopifyPartnerSelfInClosure::md::MNode>(m.v());
        const List<LoopifyPartnerSelfInClosure::md> &l_value = *l;
        _result = l_value.template fold_left<uint64_t>(
            [](uint64_t acc, const LoopifyPartnerSelfInClosure::md &m0) {
              return acc + sum_md(m0);
            },
            UINT64_C(0));
      } else {
        const auto &[x] =
            std::get<LoopifyPartnerSelfInClosure::md::MConst>(m.v());
        auto &&_sv0 = *x;
        if (std::holds_alternative<LoopifyPartnerSelfInClosure::e::Leaf>(
                _sv0.v())) {
          const auto &[n] =
              std::get<LoopifyPartnerSelfInClosure::e::Leaf>(_sv0.v());
          _result = std::move(n);
        } else {
          const auto &[m0] =
              std::get<LoopifyPartnerSelfInClosure::e::Meta>(_sv0.v());
          _stack.emplace_back(_after_sum_md{});
          _stack.emplace_back(_call{m0.get()});
        }
      }
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}

bool LoopifyPartnerSelfInClosure::check() {
  return sum_e(e::meta(md::mnode(List<LoopifyPartnerSelfInClosure::md>::cons(
      md::mconst(e::leaf(UINT64_C(2))),
      List<LoopifyPartnerSelfInClosure::md>::cons(
          md::mconst(e::meta(md::mconst(e::leaf(UINT64_C(3))))),
          List<LoopifyPartnerSelfInClosure::md>::cons(
              md::mnil(), List<LoopifyPartnerSelfInClosure::md>::nil())))))) ==
         7;
}
