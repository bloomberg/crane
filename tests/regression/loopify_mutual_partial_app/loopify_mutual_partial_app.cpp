#include "loopify_mutual_partial_app.h"

uint64_t
LoopifyMutualPartialApp::sum_e(const LoopifyMutualPartialApp::e<uint64_t> &x) {
  // Explicit stack for the non-tail recursion of sum_e.
  struct _call {
    const LoopifyMutualPartialApp::e<uint64_t> *x;
  };

  struct _after_first_sum_e {
    const LoopifyMutualPartialApp::e<uint64_t> *b;
  };

  struct _after_second_sum_e {
    uint64_t sum_e_a;
  };

  struct _after_sum_e {
    uint64_t u;
  };

  using _frame = std::variant<_call, _after_first_sum_e, _after_second_sum_e,
                              _after_sum_e>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMutualPartialApp::e<uint64_t> &x = *x_ptr;
      if (std::holds_alternative<LoopifyMutualPartialApp::e<uint64_t>::Leaf>(
              x.v())) {
        const auto &[n] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Leaf>(x.v());
        _result = std::move(n);
      } else if (
          std::holds_alternative<LoopifyMutualPartialApp::e<uint64_t>::Tag>(
              x.v())) {
        const auto &[u] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Tag>(x.v());
        _result = std::move(u);
      } else if (
          std::holds_alternative<LoopifyMutualPartialApp::e<uint64_t>::Add>(
              x.v())) {
        const auto &[a, b] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Add>(x.v());
        _stack.emplace_back(_after_first_sum_e{b.get()});
        _stack.emplace_back(_call{a.get()});
      } else {
        const auto &[m] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Meta>(x.v());
        const LoopifyMutualPartialApp::md<uint64_t> &m_value = *m;
        if (std::holds_alternative<LoopifyMutualPartialApp::md<uint64_t>::MNull>(
                m_value.v())) {
          _result = 0;
        } else if (
            std::holds_alternative<
                LoopifyMutualPartialApp::md<uint64_t>::MConst>(m_value.v())) {
          const auto &[u, x0] =
              std::get<LoopifyMutualPartialApp::md<uint64_t>::MConst>(
                  m_value.v());
          _stack.emplace_back(_after_sum_e{u});
          _stack.emplace_back(_call{x0.get()});
        } else if (std::holds_alternative<
                       LoopifyMutualPartialApp::md<uint64_t>::MNode>(
                       m_value.v())) {
          const auto &[l] =
              std::get<LoopifyMutualPartialApp::md<uint64_t>::MNode>(
                  m_value.v());
          const List<LoopifyMutualPartialApp::md<uint64_t>> &l_value = *l;
          _result = l_value.template fold_left<uint64_t>(
              [](uint64_t acc,
                 const LoopifyMutualPartialApp::md<uint64_t> &m0) {
                return acc + sum_md(m0);
              },
              UINT64_C(0));
        } else {
          const auto &[a, b] =
              std::get<LoopifyMutualPartialApp::md<uint64_t>::MPair>(
                  m_value.v());
          _result = sum_md(*a) + sum_md(*b);
        }
      }
    } else if (std::holds_alternative<_after_first_sum_e>(_popped)) {
      auto [b_ptr] = std::move(std::get<_after_first_sum_e>(_popped));
      _stack.pop_back();
      const LoopifyMutualPartialApp::e<uint64_t> &b = *b_ptr;
      _stack.emplace_back(_after_second_sum_e{_result});
      _stack.emplace_back(_call{&b});
    } else if (std::holds_alternative<_after_second_sum_e>(_popped)) {
      auto [sum_e_a] = std::move(std::get<_after_second_sum_e>(_popped));
      _stack.pop_back();
      _result = sum_e_a + _result;
    } else {
      auto [u] = std::move(std::get<_after_sum_e>(_popped));
      _stack.pop_back();
      _result = u + _result;
    }
  }
  return _result;
}

uint64_t LoopifyMutualPartialApp::sum_md(
    const LoopifyMutualPartialApp::md<uint64_t> &m) {
  // Explicit stack for the non-tail recursion of sum_md.
  struct _call {
    const LoopifyMutualPartialApp::md<uint64_t> *m;
  };

  struct _call_sum_e_entry {
    const LoopifyMutualPartialApp::e<uint64_t> *x;
  };

  struct _after_sum_e_entry {
    uint64_t u;
  };

  struct _after_first_sum_md {
    const LoopifyMutualPartialApp::md<uint64_t> *b;
  };

  struct _after_second_sum_md {
    uint64_t sum_md_a;
  };

  struct _after_first_sum_e_entry {
    const LoopifyMutualPartialApp::e<uint64_t> *b;
  };

  struct _after_second_sum_e_entry {
    uint64_t sum_e_entry_a;
  };

  using _frame =
      std::variant<_call, _call_sum_e_entry, _after_sum_e_entry,
                   _after_first_sum_md, _after_second_sum_md,
                   _after_first_sum_e_entry, _after_second_sum_e_entry>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [m_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMutualPartialApp::md<uint64_t> &m = *m_ptr;
      if (std::holds_alternative<LoopifyMutualPartialApp::md<uint64_t>::MNull>(
              m.v())) {
        _result = 0;
      } else if (
          std::holds_alternative<LoopifyMutualPartialApp::md<uint64_t>::MConst>(
              m.v())) {
        const auto &[u, x] =
            std::get<LoopifyMutualPartialApp::md<uint64_t>::MConst>(m.v());
        _stack.emplace_back(_after_sum_e_entry{u});
        _stack.emplace_back(_call_sum_e_entry{x.get()});
      } else if (
          std::holds_alternative<LoopifyMutualPartialApp::md<uint64_t>::MNode>(
              m.v())) {
        const auto &[l] =
            std::get<LoopifyMutualPartialApp::md<uint64_t>::MNode>(m.v());
        const List<LoopifyMutualPartialApp::md<uint64_t>> &l_value = *l;
        _result = l_value.template fold_left<uint64_t>(
            [](uint64_t acc, const LoopifyMutualPartialApp::md<uint64_t> &m0) {
              return acc + sum_md(m0);
            },
            UINT64_C(0));
      } else {
        const auto &[a, b] =
            std::get<LoopifyMutualPartialApp::md<uint64_t>::MPair>(m.v());
        _stack.emplace_back(_after_first_sum_md{b.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_call_sum_e_entry>(_popped)) {
      auto [x_ptr] = std::move(std::get<_call_sum_e_entry>(_popped));
      _stack.pop_back();
      const LoopifyMutualPartialApp::e<uint64_t> &x = *x_ptr;
      if (std::holds_alternative<LoopifyMutualPartialApp::e<uint64_t>::Leaf>(
              x.v())) {
        const auto &[n] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Leaf>(x.v());
        _result = std::move(n);
      } else if (
          std::holds_alternative<LoopifyMutualPartialApp::e<uint64_t>::Tag>(
              x.v())) {
        const auto &[u] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Tag>(x.v());
        _result = std::move(u);
      } else if (
          std::holds_alternative<LoopifyMutualPartialApp::e<uint64_t>::Add>(
              x.v())) {
        const auto &[a, b] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Add>(x.v());
        _stack.emplace_back(_after_first_sum_e_entry{b.get()});
        _stack.emplace_back(_call_sum_e_entry{a.get()});
      } else {
        const auto &[m0] =
            std::get<LoopifyMutualPartialApp::e<uint64_t>::Meta>(x.v());
        _stack.emplace_back(_call{m0.get()});
      }
    } else if (std::holds_alternative<_after_sum_e_entry>(_popped)) {
      auto [u] = std::move(std::get<_after_sum_e_entry>(_popped));
      _stack.pop_back();
      _result = u + _result;
    } else if (std::holds_alternative<_after_first_sum_md>(_popped)) {
      auto [b_ptr] = std::move(std::get<_after_first_sum_md>(_popped));
      _stack.pop_back();
      const LoopifyMutualPartialApp::md<uint64_t> &b = *b_ptr;
      _stack.emplace_back(_after_second_sum_md{_result});
      _stack.emplace_back(_call{&b});
    } else if (std::holds_alternative<_after_second_sum_md>(_popped)) {
      auto [sum_md_a] = std::move(std::get<_after_second_sum_md>(_popped));
      _stack.pop_back();
      _result = sum_md_a + _result;
    } else if (std::holds_alternative<_after_first_sum_e_entry>(_popped)) {
      auto [b_ptr] = std::move(std::get<_after_first_sum_e_entry>(_popped));
      _stack.pop_back();
      const LoopifyMutualPartialApp::e<uint64_t> &b = *b_ptr;
      _stack.emplace_back(_after_second_sum_e_entry{_result});
      _stack.emplace_back(_call_sum_e_entry{&b});
    } else {
      auto [sum_e_entry_a] =
          std::move(std::get<_after_second_sum_e_entry>(_popped));
      _stack.pop_back();
      _result = sum_e_entry_a + _result;
    }
  }
  return _result;
}

bool LoopifyMutualPartialApp::check() {
  return sum_e(ft_e<LoopifyMutualPartialApp::endo_double, uint64_t, uint64_t>(
      [](uint64_t u) { return u + 100; },
      sample)) ==
         327;
}
