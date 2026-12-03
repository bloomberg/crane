#include "loopify_mutual_result_types.h"

LoopifyMutualResultTypes::e
LoopifyMutualResultTypes::dbl_e(const LoopifyMutualResultTypes::e &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualResultTypes::e *x;
  };

  struct _after_first_dbl_e {
    const LoopifyMutualResultTypes::e *b;
  };

  struct _after_second_dbl_e {
    LoopifyMutualResultTypes::e dbl_e_a;
  };

  struct _after_dbl_e {};

  using _frame = std::variant<_call, _after_first_dbl_e, _after_second_dbl_e,
                              _after_dbl_e>;
  LoopifyMutualResultTypes::e _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualResultTypes::e &x = *std::get<_call>(_popped).x;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualResultTypes::e::Leaf>(x.v())) {
        const auto &[n] = std::get<LoopifyMutualResultTypes::e::Leaf>(x.v());
        _result = e::leaf(2 * n);
      } else if (
              std::holds_alternative<LoopifyMutualResultTypes::e::Add>(x.v())) {
        const auto &[a, b] = std::get<LoopifyMutualResultTypes::e::Add>(x.v());
        _stack.emplace_back(_after_first_dbl_e{b.get()});
        _stack.emplace_back(_call{a.get()});
      } else {
        const auto &[m] = std::get<LoopifyMutualResultTypes::e::Meta>(x.v());
        if (std::holds_alternative<LoopifyMutualResultTypes::md::MNull>(m->v())) {
          _result = e::meta(md::mnull());
        } else if (std::holds_alternative<LoopifyMutualResultTypes::md::MConst>(
                       m->v())) {
          const auto &[x0] =
              std::get<LoopifyMutualResultTypes::md::MConst>(m->v());
          _stack.emplace_back(_after_dbl_e{});
          _stack.emplace_back(_call{x0.get()});
        } else {
          const auto &[a, b] =
              std::get<LoopifyMutualResultTypes::md::MPair>(m->v());
          _result = e::meta(md::mpair(dbl_md(*a), dbl_md(*b)));
        }
      }
    } else if (std::holds_alternative<_after_first_dbl_e>(_popped)) {
      const LoopifyMutualResultTypes::e &b =
          *std::get<_after_first_dbl_e>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_dbl_e{std::move(_result)});
      _stack.emplace_back(_call{&b});
    } else if (std::holds_alternative<_after_second_dbl_e>(_popped)) {
      auto [dbl_e_a] = std::move(std::get<_after_second_dbl_e>(_popped));
      _stack.pop_back();
      _result = e::add(std::move(dbl_e_a), std::move(_result));
    } else {
      _stack.pop_back();
      _result = e::meta(md::mconst(std::move(_result)));
    }
  }
  return _result;
}

LoopifyMutualResultTypes::md
LoopifyMutualResultTypes::dbl_md(const LoopifyMutualResultTypes::md &m) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualResultTypes::md *m;
  };

  struct _after_dbl_md {};

  struct _after_first_dbl_md {
    const LoopifyMutualResultTypes::md *b;
  };

  struct _after_second_dbl_md {
    LoopifyMutualResultTypes::md dbl_md_a;
  };

  using _frame = std::variant<_call, _after_dbl_md, _after_first_dbl_md,
                              _after_second_dbl_md>;
  LoopifyMutualResultTypes::md _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualResultTypes::md &m = *std::get<_call>(_popped).m;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualResultTypes::md::MNull>(m.v())) {
        _result = md::mnull();
      } else if (std::holds_alternative<LoopifyMutualResultTypes::md::MConst>(
                     m.v())) {
        const auto &[x] = std::get<LoopifyMutualResultTypes::md::MConst>(m.v());
        if (std::holds_alternative<LoopifyMutualResultTypes::e::Leaf>(x->v())) {
          const auto &[n] = std::get<LoopifyMutualResultTypes::e::Leaf>(x->v());
          _result = md::mconst(e::leaf(2 * n));
        } else if (std::holds_alternative<LoopifyMutualResultTypes::e::Add>(
                       x->v())) {
          const auto &[a, b] =
              std::get<LoopifyMutualResultTypes::e::Add>(x->v());
          _result = md::mconst(e::add(dbl_e(*a), dbl_e(*b)));
        } else {
          const auto &[m0] =
              std::get<LoopifyMutualResultTypes::e::Meta>(x->v());
          _stack.emplace_back(_after_dbl_md{});
          _stack.emplace_back(_call{m0.get()});
        }
      } else {
        const auto &[a, b] =
            std::get<LoopifyMutualResultTypes::md::MPair>(m.v());
        _stack.emplace_back(_after_first_dbl_md{b.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_after_dbl_md>(_popped)) {
      _stack.pop_back();
      _result = md::mconst(e::meta(std::move(_result)));
    } else if (std::holds_alternative<_after_first_dbl_md>(_popped)) {
      const LoopifyMutualResultTypes::md &b =
          *std::get<_after_first_dbl_md>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_dbl_md{std::move(_result)});
      _stack.emplace_back(_call{&b});
    } else {
      auto [dbl_md_a] = std::move(std::get<_after_second_dbl_md>(_popped));
      _stack.pop_back();
      _result = md::mpair(std::move(dbl_md_a), std::move(_result));
    }
  }
  return _result;
}

uint64_t LoopifyMutualResultTypes::sum_e(const LoopifyMutualResultTypes::e &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualResultTypes::e *x;
  };

  struct _call_sum_md_entry {
    const LoopifyMutualResultTypes::md *m;
  };

  struct _after_first_sum_e {
    const LoopifyMutualResultTypes::e *b;
  };

  struct _after_second_sum_e {
    uint64_t sum_e_a;
  };

  struct _after_first_sum_md_entry {
    const LoopifyMutualResultTypes::md *b;
  };

  struct _after_second_sum_md_entry {
    uint64_t sum_md_entry_a;
  };

  struct _after_first_sum_md_entry_in_MPair {
    const LoopifyMutualResultTypes::md *b;
  };

  struct _after_second_sum_md_entry_in_MPair {
    uint64_t sum_md_entry_a;
  };

  using _frame = std::variant<
      _call, _call_sum_md_entry, _after_first_sum_e, _after_second_sum_e,
      _after_first_sum_md_entry, _after_second_sum_md_entry,
      _after_first_sum_md_entry_in_MPair, _after_second_sum_md_entry_in_MPair>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualResultTypes::e &x = *std::get<_call>(_popped).x;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualResultTypes::e::Leaf>(x.v())) {
        const auto &[n] = std::get<LoopifyMutualResultTypes::e::Leaf>(x.v());
        _result = std::move(n);
      } else if (
              std::holds_alternative<LoopifyMutualResultTypes::e::Add>(x.v())) {
        const auto &[a, b] = std::get<LoopifyMutualResultTypes::e::Add>(x.v());
        _stack.emplace_back(_after_first_sum_e{b.get()});
        _stack.emplace_back(_call{a.get()});
      } else {
        const auto &[m] = std::get<LoopifyMutualResultTypes::e::Meta>(x.v());
        if (std::holds_alternative<LoopifyMutualResultTypes::md::MNull>(m->v())) {
          _result = 0;
        } else if (std::holds_alternative<LoopifyMutualResultTypes::md::MConst>(
                       m->v())) {
          const auto &[x0] =
              std::get<LoopifyMutualResultTypes::md::MConst>(m->v());
          _stack.emplace_back(_call{x0.get()});
        } else {
          const auto &[a, b] =
              std::get<LoopifyMutualResultTypes::md::MPair>(m->v());
          _stack.emplace_back(_after_first_sum_md_entry{b.get()});
          _stack.emplace_back(_call_sum_md_entry{a.get()});
        }
      }
    } else if (std::holds_alternative<_call_sum_md_entry>(_popped)) {
      const LoopifyMutualResultTypes::md &m =
          *std::get<_call_sum_md_entry>(_popped).m;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualResultTypes::md::MNull>(m.v())) {
        _result = 0;
      } else if (std::holds_alternative<LoopifyMutualResultTypes::md::MConst>(
                     m.v())) {
        const auto &[x0] =
            std::get<LoopifyMutualResultTypes::md::MConst>(m.v());
        _stack.emplace_back(_call{x0.get()});
      } else {
        const auto &[a, b] =
            std::get<LoopifyMutualResultTypes::md::MPair>(m.v());
        _stack.emplace_back(_after_first_sum_md_entry_in_MPair{b.get()});
        _stack.emplace_back(_call_sum_md_entry{a.get()});
      }
    } else if (std::holds_alternative<_after_first_sum_e>(_popped)) {
      const LoopifyMutualResultTypes::e &b =
          *std::get<_after_first_sum_e>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_e{_result});
      _stack.emplace_back(_call{&b});
    } else if (std::holds_alternative<_after_second_sum_e>(_popped)) {
      auto [sum_e_a] = std::move(std::get<_after_second_sum_e>(_popped));
      _stack.pop_back();
      _result = sum_e_a + _result;
    } else if (std::holds_alternative<_after_first_sum_md_entry>(_popped)) {
      const LoopifyMutualResultTypes::md &b =
          *std::get<_after_first_sum_md_entry>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_md_entry{_result});
      _stack.emplace_back(_call_sum_md_entry{&b});
    } else if (std::holds_alternative<_after_second_sum_md_entry>(_popped)) {
      auto [sum_md_entry_a] =
          std::move(std::get<_after_second_sum_md_entry>(_popped));
      _stack.pop_back();
      _result = sum_md_entry_a + _result;
    } else if (std::holds_alternative<_after_first_sum_md_entry_in_MPair>(
                   _popped)) {
      const LoopifyMutualResultTypes::md &b =
          *std::get<_after_first_sum_md_entry_in_MPair>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_md_entry_in_MPair{_result});
      _stack.emplace_back(_call_sum_md_entry{&b});
    } else {
      auto [sum_md_entry_a] =
          std::move(std::get<_after_second_sum_md_entry_in_MPair>(_popped));
      _stack.pop_back();
      _result = sum_md_entry_a + _result;
    }
  }
  return _result;
}

uint64_t
LoopifyMutualResultTypes::sum_md(const LoopifyMutualResultTypes::md &m) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualResultTypes::md *m;
  };

  struct _call_sum_e_entry {
    const LoopifyMutualResultTypes::e *x;
  };

  struct _after_first_sum_e_entry {
    const LoopifyMutualResultTypes::e *b;
  };

  struct _after_second_sum_e_entry {
    uint64_t sum_e_entry_a;
  };

  struct _after_first_sum_md {
    const LoopifyMutualResultTypes::md *b;
  };

  struct _after_second_sum_md {
    uint64_t sum_md_a;
  };

  struct _after_first_sum_e_entry_in_Add {
    const LoopifyMutualResultTypes::e *b;
  };

  struct _after_second_sum_e_entry_in_Add {
    uint64_t sum_e_entry_a;
  };

  using _frame = std::variant<
      _call, _call_sum_e_entry, _after_first_sum_e_entry,
      _after_second_sum_e_entry, _after_first_sum_md, _after_second_sum_md,
      _after_first_sum_e_entry_in_Add, _after_second_sum_e_entry_in_Add>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualResultTypes::md &m = *std::get<_call>(_popped).m;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualResultTypes::md::MNull>(m.v())) {
        _result = 0;
      } else if (std::holds_alternative<LoopifyMutualResultTypes::md::MConst>(
                     m.v())) {
        const auto &[x] = std::get<LoopifyMutualResultTypes::md::MConst>(m.v());
        if (std::holds_alternative<LoopifyMutualResultTypes::e::Leaf>(x->v())) {
          const auto &[n] = std::get<LoopifyMutualResultTypes::e::Leaf>(x->v());
          _result = std::move(n);
        } else if (std::holds_alternative<LoopifyMutualResultTypes::e::Add>(
                       x->v())) {
          const auto &[a, b] =
              std::get<LoopifyMutualResultTypes::e::Add>(x->v());
          _stack.emplace_back(_after_first_sum_e_entry{b.get()});
          _stack.emplace_back(_call_sum_e_entry{a.get()});
        } else {
          const auto &[m0] =
              std::get<LoopifyMutualResultTypes::e::Meta>(x->v());
          _stack.emplace_back(_call{m0.get()});
        }
      } else {
        const auto &[a, b] =
            std::get<LoopifyMutualResultTypes::md::MPair>(m.v());
        _stack.emplace_back(_after_first_sum_md{b.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_call_sum_e_entry>(_popped)) {
      const LoopifyMutualResultTypes::e &x =
          *std::get<_call_sum_e_entry>(_popped).x;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualResultTypes::e::Leaf>(x.v())) {
        const auto &[n] = std::get<LoopifyMutualResultTypes::e::Leaf>(x.v());
        _result = std::move(n);
      } else if (
              std::holds_alternative<LoopifyMutualResultTypes::e::Add>(x.v())) {
        const auto &[a, b] = std::get<LoopifyMutualResultTypes::e::Add>(x.v());
        _stack.emplace_back(_after_first_sum_e_entry_in_Add{b.get()});
        _stack.emplace_back(_call_sum_e_entry{a.get()});
      } else {
        const auto &[m0] = std::get<LoopifyMutualResultTypes::e::Meta>(x.v());
        _stack.emplace_back(_call{m0.get()});
      }
    } else if (std::holds_alternative<_after_first_sum_e_entry>(_popped)) {
      const LoopifyMutualResultTypes::e &b =
          *std::get<_after_first_sum_e_entry>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_e_entry{_result});
      _stack.emplace_back(_call_sum_e_entry{&b});
    } else if (std::holds_alternative<_after_second_sum_e_entry>(_popped)) {
      auto [sum_e_entry_a] =
          std::move(std::get<_after_second_sum_e_entry>(_popped));
      _stack.pop_back();
      _result = sum_e_entry_a + _result;
    } else if (std::holds_alternative<_after_first_sum_md>(_popped)) {
      const LoopifyMutualResultTypes::md &b =
          *std::get<_after_first_sum_md>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_md{_result});
      _stack.emplace_back(_call{&b});
    } else if (std::holds_alternative<_after_second_sum_md>(_popped)) {
      auto [sum_md_a] = std::move(std::get<_after_second_sum_md>(_popped));
      _stack.pop_back();
      _result = sum_md_a + _result;
    } else if (std::holds_alternative<_after_first_sum_e_entry_in_Add>(_popped)) {
      const LoopifyMutualResultTypes::e &b =
          *std::get<_after_first_sum_e_entry_in_Add>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_e_entry_in_Add{_result});
      _stack.emplace_back(_call_sum_e_entry{&b});
    } else {
      auto [sum_e_entry_a] =
          std::move(std::get<_after_second_sum_e_entry_in_Add>(_popped));
      _stack.pop_back();
      _result = sum_e_entry_a + _result;
    }
  }
  return _result;
}

bool LoopifyMutualResultTypes::check() { return sum_e(dbl_e(sample)) == 20; }
