#include "section_mutual_native.h"

uint64_t
SectionMutualNative::sec_expr(const crane::fn<uint64_t(uint64_t)> &leaf,
                              const SectionMutualNative::expr &e) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const SectionMutualNative::expr *e;
    crane::fn<uint64_t(uint64_t)> leaf;
  };

  struct _call_sec_query_entry {
    const SectionMutualNative::query *q;
    crane::fn<uint64_t(uint64_t)> leaf0;
  };

  struct _after_first_sec_expr {
    crane::fn<uint64_t(uint64_t)> leaf;
    const SectionMutualNative::expr *b;
  };

  struct _after_second_sec_expr {
    uint64_t sec_expr_result;
  };

  struct _after_first_sec_expr_in_QWhere {
    crane::fn<uint64_t(uint64_t)> leaf;
    const SectionMutualNative::query *q1;
  };

  struct _after_second_sec_query_entry {
    uint64_t sec_expr_result;
  };

  struct _after_first_sec_expr_in_QWhere_2 {
    crane::fn<uint64_t(uint64_t)> leaf0;
    const SectionMutualNative::query *q1;
  };

  struct _after_second_sec_query_entry_in_QWhere {
    uint64_t sec_expr_result;
  };

  using _frame = std::variant<
      _call, _call_sec_query_entry, _after_first_sec_expr,
      _after_second_sec_expr, _after_first_sec_expr_in_QWhere,
      _after_second_sec_query_entry, _after_first_sec_expr_in_QWhere_2,
      _after_second_sec_query_entry_in_QWhere>;
  uint64_t _result{};
  crane::nested_stack<_frame> _stack;
  _stack.emplace_back(_call{&e, leaf});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const SectionMutualNative::expr &e = *std::get<_call>(_popped).e;
      auto [_, leaf] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::expr::ELit>(e.v())) {
        const auto &[n] = std::get<SectionMutualNative::expr::ELit>(e.v());
        _result = leaf(n);
      } else if (std::holds_alternative<SectionMutualNative::expr::EAnd>(e.v())) {
        const auto &[a, b] = std::get<SectionMutualNative::expr::EAnd>(e.v());
        _stack.emplace_back(_after_first_sec_expr{leaf, b.get()});
        _stack.emplace_back(_call{a.get(), std::move(leaf)});
      } else {
        const auto &[q] = std::get<SectionMutualNative::expr::ESub>(e.v());
        if (std::holds_alternative<SectionMutualNative::query::QTable>(q->v())) {
          const auto &[n] =
              std::get<SectionMutualNative::query::QTable>(q->v());
          _result = std::move(n);
        } else {
          const auto &[e0, q1] =
              std::get<SectionMutualNative::query::QWhere>(q->v());
          _stack.emplace_back(_after_first_sec_expr_in_QWhere{leaf, q1.get()});
          _stack.emplace_back(_call{e0.get(), std::move(leaf)});
        }
      }
    } else if (std::holds_alternative<_call_sec_query_entry>(_popped)) {
      const SectionMutualNative::query &q =
          *std::get<_call_sec_query_entry>(_popped).q;
      auto [_, leaf0] = std::move(std::get<_call_sec_query_entry>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::query::QTable>(q.v())) {
        const auto &[n] = std::get<SectionMutualNative::query::QTable>(q.v());
        _result = std::move(n);
      } else {
        const auto &[e0, q1] =
            std::get<SectionMutualNative::query::QWhere>(q.v());
        _stack.emplace_back(_after_first_sec_expr_in_QWhere_2{leaf0, q1.get()});
        _stack.emplace_back(_call{e0.get(), std::move(leaf0)});
      }
    } else if (std::holds_alternative<_after_first_sec_expr>(_popped)) {
      const SectionMutualNative::expr &b =
          *std::get<_after_first_sec_expr>(_popped).b;
      auto [leaf, _] = std::move(std::get<_after_first_sec_expr>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sec_expr{_result});
      _stack.emplace_back(_call{&b, std::move(leaf)});
    } else if (std::holds_alternative<_after_second_sec_expr>(_popped)) {
      auto [sec_expr_result] =
          std::move(std::get<_after_second_sec_expr>(_popped));
      _stack.pop_back();
      _result = sec_expr_result + _result;
    } else if (std::holds_alternative<_after_first_sec_expr_in_QWhere>(_popped)) {
      const SectionMutualNative::query &q1 =
          *std::get<_after_first_sec_expr_in_QWhere>(_popped).q1;
      auto [leaf, _] =
          std::move(std::get<_after_first_sec_expr_in_QWhere>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sec_query_entry{_result});
      _stack.emplace_back(_call_sec_query_entry{&q1, std::move(leaf)});
    } else if (std::holds_alternative<_after_second_sec_query_entry>(_popped)) {
      auto [sec_expr_result] =
          std::move(std::get<_after_second_sec_query_entry>(_popped));
      _stack.pop_back();
      _result = sec_expr_result + _result;
    } else if (std::holds_alternative<_after_first_sec_expr_in_QWhere_2>(
                   _popped)) {
      const SectionMutualNative::query &q1 =
          *std::get<_after_first_sec_expr_in_QWhere_2>(_popped).q1;
      auto [leaf0, _] =
          std::move(std::get<_after_first_sec_expr_in_QWhere_2>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sec_query_entry_in_QWhere{_result});
      _stack.emplace_back(_call_sec_query_entry{&q1, std::move(leaf0)});
    } else {
      auto [sec_expr_result] =
          std::move(std::get<_after_second_sec_query_entry_in_QWhere>(_popped));
      _stack.pop_back();
      _result = sec_expr_result + _result;
    }
  }
  return _result;
}

uint64_t
SectionMutualNative::sec_query(const crane::fn<uint64_t(uint64_t)> &leaf,
                               const SectionMutualNative::query &q) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const SectionMutualNative::query *q;
    crane::fn<uint64_t(uint64_t)> leaf;
  };

  struct _call_sec_expr_entry {
    const SectionMutualNative::expr *e;
    crane::fn<uint64_t(uint64_t)> leaf0;
  };

  struct _after_first_sec_expr_entry {
    crane::fn<uint64_t(uint64_t)> leaf;
    const SectionMutualNative::query *q1;
  };

  struct _after_second_sec_query {
    uint64_t sec_expr_entry_result;
  };

  struct _after_first_sec_expr_entry_in_EAnd {
    crane::fn<uint64_t(uint64_t)> leaf0;
    const SectionMutualNative::expr *b;
  };

  struct _after_second_sec_expr_entry {
    uint64_t sec_expr_entry_result;
  };

  using _frame =
      std::variant<_call, _call_sec_expr_entry, _after_first_sec_expr_entry,
                   _after_second_sec_query, _after_first_sec_expr_entry_in_EAnd,
                   _after_second_sec_expr_entry>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&q, leaf});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const SectionMutualNative::query &q = *std::get<_call>(_popped).q;
      auto [_, leaf] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::query::QTable>(q.v())) {
        const auto &[n] = std::get<SectionMutualNative::query::QTable>(q.v());
        _result = std::move(n);
      } else {
        const auto &[e, q1] =
            std::get<SectionMutualNative::query::QWhere>(q.v());
        _stack.emplace_back(_after_first_sec_expr_entry{leaf, q1.get()});
        _stack.emplace_back(_call_sec_expr_entry{e.get(), std::move(leaf)});
      }
    } else if (std::holds_alternative<_call_sec_expr_entry>(_popped)) {
      const SectionMutualNative::expr &e =
          *std::get<_call_sec_expr_entry>(_popped).e;
      auto [_, leaf0] = std::move(std::get<_call_sec_expr_entry>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::expr::ELit>(e.v())) {
        const auto &[n] = std::get<SectionMutualNative::expr::ELit>(e.v());
        _result = leaf0(n);
      } else if (std::holds_alternative<SectionMutualNative::expr::EAnd>(e.v())) {
        const auto &[a, b] = std::get<SectionMutualNative::expr::EAnd>(e.v());
        _stack.emplace_back(_after_first_sec_expr_entry_in_EAnd{leaf0,
                                                                b.get()});
        _stack.emplace_back(_call_sec_expr_entry{a.get(), std::move(leaf0)});
      } else {
        const auto &[q0] = std::get<SectionMutualNative::expr::ESub>(e.v());
        _stack.emplace_back(_call{q0.get(), std::move(leaf0)});
      }
    } else if (std::holds_alternative<_after_first_sec_expr_entry>(_popped)) {
      const SectionMutualNative::query &q1 =
          *std::get<_after_first_sec_expr_entry>(_popped).q1;
      auto [leaf, _] =
          std::move(std::get<_after_first_sec_expr_entry>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sec_query{_result});
      _stack.emplace_back(_call{&q1, std::move(leaf)});
    } else if (std::holds_alternative<_after_second_sec_query>(_popped)) {
      auto [sec_expr_entry_result] =
          std::move(std::get<_after_second_sec_query>(_popped));
      _stack.pop_back();
      _result = sec_expr_entry_result + _result;
    } else if (std::holds_alternative<_after_first_sec_expr_entry_in_EAnd>(
                   _popped)) {
      const SectionMutualNative::expr &b =
          *std::get<_after_first_sec_expr_entry_in_EAnd>(_popped).b;
      auto [leaf0, _] =
          std::move(std::get<_after_first_sec_expr_entry_in_EAnd>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sec_expr_entry{_result});
      _stack.emplace_back(_call_sec_expr_entry{&b, std::move(leaf0)});
    } else {
      auto [sec_expr_entry_result] =
          std::move(std::get<_after_second_sec_expr_entry>(_popped));
      _stack.pop_back();
      _result = sec_expr_entry_result + _result;
    }
  }
  return _result;
}

uint64_t
SectionMutualNative::par_expr(const crane::fn<uint64_t(uint64_t)> &leaf,
                              const SectionMutualNative::expr &e) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const SectionMutualNative::expr *e;
    crane::fn<uint64_t(uint64_t)> leaf;
  };

  struct _call_par_query_entry {
    const SectionMutualNative::query *q;
    crane::fn<uint64_t(uint64_t)> leaf0;
  };

  struct _after_first_par_expr {
    crane::fn<uint64_t(uint64_t)> leaf;
    const SectionMutualNative::expr *b;
  };

  struct _after_second_par_expr {
    uint64_t par_expr_result;
  };

  struct _after_first_par_expr_in_QWhere {
    crane::fn<uint64_t(uint64_t)> leaf;
    const SectionMutualNative::query *q1;
  };

  struct _after_second_par_query_entry {
    uint64_t par_expr_result;
  };

  struct _after_first_par_expr_in_QWhere_2 {
    crane::fn<uint64_t(uint64_t)> leaf0;
    const SectionMutualNative::query *q1;
  };

  struct _after_second_par_query_entry_in_QWhere {
    uint64_t par_expr_result;
  };

  using _frame = std::variant<
      _call, _call_par_query_entry, _after_first_par_expr,
      _after_second_par_expr, _after_first_par_expr_in_QWhere,
      _after_second_par_query_entry, _after_first_par_expr_in_QWhere_2,
      _after_second_par_query_entry_in_QWhere>;
  uint64_t _result{};
  crane::nested_stack<_frame> _stack;
  _stack.emplace_back(_call{&e, leaf});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const SectionMutualNative::expr &e = *std::get<_call>(_popped).e;
      auto [_, leaf] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::expr::ELit>(e.v())) {
        const auto &[n] = std::get<SectionMutualNative::expr::ELit>(e.v());
        _result = leaf(n);
      } else if (std::holds_alternative<SectionMutualNative::expr::EAnd>(e.v())) {
        const auto &[a, b] = std::get<SectionMutualNative::expr::EAnd>(e.v());
        _stack.emplace_back(_after_first_par_expr{leaf, b.get()});
        _stack.emplace_back(_call{a.get(), std::move(leaf)});
      } else {
        const auto &[q] = std::get<SectionMutualNative::expr::ESub>(e.v());
        if (std::holds_alternative<SectionMutualNative::query::QTable>(q->v())) {
          const auto &[n] =
              std::get<SectionMutualNative::query::QTable>(q->v());
          _result = std::move(n);
        } else {
          const auto &[e0, q1] =
              std::get<SectionMutualNative::query::QWhere>(q->v());
          _stack.emplace_back(_after_first_par_expr_in_QWhere{leaf, q1.get()});
          _stack.emplace_back(_call{e0.get(), std::move(leaf)});
        }
      }
    } else if (std::holds_alternative<_call_par_query_entry>(_popped)) {
      const SectionMutualNative::query &q =
          *std::get<_call_par_query_entry>(_popped).q;
      auto [_, leaf0] = std::move(std::get<_call_par_query_entry>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::query::QTable>(q.v())) {
        const auto &[n] = std::get<SectionMutualNative::query::QTable>(q.v());
        _result = std::move(n);
      } else {
        const auto &[e0, q1] =
            std::get<SectionMutualNative::query::QWhere>(q.v());
        _stack.emplace_back(_after_first_par_expr_in_QWhere_2{leaf0, q1.get()});
        _stack.emplace_back(_call{e0.get(), std::move(leaf0)});
      }
    } else if (std::holds_alternative<_after_first_par_expr>(_popped)) {
      const SectionMutualNative::expr &b =
          *std::get<_after_first_par_expr>(_popped).b;
      auto [leaf, _] = std::move(std::get<_after_first_par_expr>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_par_expr{_result});
      _stack.emplace_back(_call{&b, std::move(leaf)});
    } else if (std::holds_alternative<_after_second_par_expr>(_popped)) {
      auto [par_expr_result] =
          std::move(std::get<_after_second_par_expr>(_popped));
      _stack.pop_back();
      _result = par_expr_result + _result;
    } else if (std::holds_alternative<_after_first_par_expr_in_QWhere>(_popped)) {
      const SectionMutualNative::query &q1 =
          *std::get<_after_first_par_expr_in_QWhere>(_popped).q1;
      auto [leaf, _] =
          std::move(std::get<_after_first_par_expr_in_QWhere>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_par_query_entry{_result});
      _stack.emplace_back(_call_par_query_entry{&q1, std::move(leaf)});
    } else if (std::holds_alternative<_after_second_par_query_entry>(_popped)) {
      auto [par_expr_result] =
          std::move(std::get<_after_second_par_query_entry>(_popped));
      _stack.pop_back();
      _result = par_expr_result + _result;
    } else if (std::holds_alternative<_after_first_par_expr_in_QWhere_2>(
                   _popped)) {
      const SectionMutualNative::query &q1 =
          *std::get<_after_first_par_expr_in_QWhere_2>(_popped).q1;
      auto [leaf0, _] =
          std::move(std::get<_after_first_par_expr_in_QWhere_2>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_par_query_entry_in_QWhere{_result});
      _stack.emplace_back(_call_par_query_entry{&q1, std::move(leaf0)});
    } else {
      auto [par_expr_result] =
          std::move(std::get<_after_second_par_query_entry_in_QWhere>(_popped));
      _stack.pop_back();
      _result = par_expr_result + _result;
    }
  }
  return _result;
}

uint64_t
SectionMutualNative::par_query(const crane::fn<uint64_t(uint64_t)> &leaf,
                               const SectionMutualNative::query &q) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const SectionMutualNative::query *q;
    crane::fn<uint64_t(uint64_t)> leaf;
  };

  struct _call_par_expr_entry {
    const SectionMutualNative::expr *e;
    crane::fn<uint64_t(uint64_t)> leaf0;
  };

  struct _after_first_par_expr_entry {
    crane::fn<uint64_t(uint64_t)> leaf;
    const SectionMutualNative::query *q1;
  };

  struct _after_second_par_query {
    uint64_t par_expr_entry_result;
  };

  struct _after_first_par_expr_entry_in_EAnd {
    crane::fn<uint64_t(uint64_t)> leaf0;
    const SectionMutualNative::expr *b;
  };

  struct _after_second_par_expr_entry {
    uint64_t par_expr_entry_result;
  };

  using _frame =
      std::variant<_call, _call_par_expr_entry, _after_first_par_expr_entry,
                   _after_second_par_query, _after_first_par_expr_entry_in_EAnd,
                   _after_second_par_expr_entry>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&q, leaf});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const SectionMutualNative::query &q = *std::get<_call>(_popped).q;
      auto [_, leaf] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::query::QTable>(q.v())) {
        const auto &[n] = std::get<SectionMutualNative::query::QTable>(q.v());
        _result = std::move(n);
      } else {
        const auto &[e, q1] =
            std::get<SectionMutualNative::query::QWhere>(q.v());
        _stack.emplace_back(_after_first_par_expr_entry{leaf, q1.get()});
        _stack.emplace_back(_call_par_expr_entry{e.get(), std::move(leaf)});
      }
    } else if (std::holds_alternative<_call_par_expr_entry>(_popped)) {
      const SectionMutualNative::expr &e =
          *std::get<_call_par_expr_entry>(_popped).e;
      auto [_, leaf0] = std::move(std::get<_call_par_expr_entry>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<SectionMutualNative::expr::ELit>(e.v())) {
        const auto &[n] = std::get<SectionMutualNative::expr::ELit>(e.v());
        _result = leaf0(n);
      } else if (std::holds_alternative<SectionMutualNative::expr::EAnd>(e.v())) {
        const auto &[a, b] = std::get<SectionMutualNative::expr::EAnd>(e.v());
        _stack.emplace_back(_after_first_par_expr_entry_in_EAnd{leaf0,
                                                                b.get()});
        _stack.emplace_back(_call_par_expr_entry{a.get(), std::move(leaf0)});
      } else {
        const auto &[q0] = std::get<SectionMutualNative::expr::ESub>(e.v());
        _stack.emplace_back(_call{q0.get(), std::move(leaf0)});
      }
    } else if (std::holds_alternative<_after_first_par_expr_entry>(_popped)) {
      const SectionMutualNative::query &q1 =
          *std::get<_after_first_par_expr_entry>(_popped).q1;
      auto [leaf, _] =
          std::move(std::get<_after_first_par_expr_entry>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_par_query{_result});
      _stack.emplace_back(_call{&q1, std::move(leaf)});
    } else if (std::holds_alternative<_after_second_par_query>(_popped)) {
      auto [par_expr_entry_result] =
          std::move(std::get<_after_second_par_query>(_popped));
      _stack.pop_back();
      _result = par_expr_entry_result + _result;
    } else if (std::holds_alternative<_after_first_par_expr_entry_in_EAnd>(
                   _popped)) {
      const SectionMutualNative::expr &b =
          *std::get<_after_first_par_expr_entry_in_EAnd>(_popped).b;
      auto [leaf0, _] =
          std::move(std::get<_after_first_par_expr_entry_in_EAnd>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_par_expr_entry{_result});
      _stack.emplace_back(_call_par_expr_entry{&b, std::move(leaf0)});
    } else {
      auto [par_expr_entry_result] =
          std::move(std::get<_after_second_par_expr_entry>(_popped));
      _stack.pop_back();
      _result = par_expr_entry_result + _result;
    }
  }
  return _result;
}

SectionMutualNative::expr
SectionMutualNative::chain(uint64_t n, SectionMutualNative::expr e) {
  SectionMutualNative::expr cur_e = std::move(e);
  while (n != 0) {
    cur_e = expr::eand(std::move(cur_e), expr::elit(0));
    --n;
  }
  return cur_e;
}

uint64_t SectionMutualNative::t(uint64_t n) {
  return sec_query(
      [](uint64_t x) { return x + 1; },
      query::qwhere(chain(n, expr::elit(0)), query::qtable(0)));
}

uint64_t SectionMutualNative::u(uint64_t n) {
  return par_query(
      [](uint64_t x) { return x + 1; },
      query::qwhere(chain(n, expr::elit(0)), query::qtable(0)));
}
