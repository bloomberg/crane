#include "pos_add_loopify_reuse_shared.h"

Positive Coq_Pos::succ(const Positive &x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_2 = crane::immortal(Positive::xo(Positive::xh()));
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<Positive> _root{};
  crane::shared_box<Positive> *_write = nullptr;
  const Positive *cur_x = &x;
  while (true) {
    if (crane::holds_alternative<Positive::XI>(cur_x->v())) {
      const auto &[p] = crane::get<Positive::XI>(cur_x->v());
      auto _cell = Positive::XO(nullptr);
      Positive &_node = _write ? *(*_write = crane::shared_box<Positive>::make(
                                       std::move(_cell)))
                               : _root.emplace(std::move(_cell));
      _write = &crane::get<Positive::XO>(_node.v_mut()).a0;
      cur_x = p.get();
      continue;
    } else if (crane::holds_alternative<Positive::XO>(cur_x->v())) {
      const auto &[p] = crane::get<Positive::XO>(cur_x->v());
      auto _value = Positive::xi(*p);
      (_write ? *(*_write =
                      crane::shared_box<Positive>::make(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      auto _value = pos_2;
      (_write ? *(*_write =
                      crane::shared_box<Positive>::make(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
  }
  return std::move(*_root);
}

Positive Coq_Pos::add(const Positive &x, const Positive &y) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_2 = crane::immortal(Positive::xo(Positive::xh()));
  static const auto pos_3 = crane::immortal(Positive::xi(Positive::xh()));

  // Explicit stack for the non-tail recursion of add.
  struct _call {
    const Positive *y;
    const Positive *x;
  };

  struct _call_add_carry_entry {
    Positive y0;
    Positive x0;
  };

  struct _after_add_carry_entry {};

  struct _after_add {};

  struct _after_add_in_XI {};

  struct _after_add_in_XO {};

  struct _after_add_carry_entry_in_XI {};

  struct _after_add_carry_entry_in_XO {};

  struct _after_add_carry_entry_in_XI_2 {};

  struct _after_add_in_XO_2 {};

  using _frame =
      std::variant<_call, _call_add_carry_entry, _after_add_carry_entry,
                   _after_add, _after_add_in_XI, _after_add_in_XO,
                   _after_add_carry_entry_in_XI, _after_add_carry_entry_in_XO,
                   _after_add_carry_entry_in_XI_2, _after_add_in_XO_2>;
  Positive _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&y, &x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [y_ptr, x_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const Positive &y = *y_ptr;
      const Positive &x = *x_ptr;
      if (crane::holds_alternative<Positive::XI>(x.v())) {
        const auto &[p] = crane::get<Positive::XI>(x.v());
        if (crane::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = crane::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_carry_entry{});
          _stack.emplace_back(_call_add_carry_entry{*q, *p});
        } else if (crane::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = crane::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else if (crane::holds_alternative<Positive::XO>(x.v())) {
        const auto &[p] = crane::get<Positive::XO>(x.v());
        if (crane::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = crane::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_in_XI{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (crane::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = crane::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add_in_XO{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xi(*p);
        }
      } else {
        if (crane::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = crane::get<Positive::XI>(y.v());
          _result = Positive::xo(succ(*q));
        } else if (crane::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = crane::get<Positive::XO>(y.v());
          _result = Positive::xi(*q);
        } else {
          _result = pos_2;
        }
      }
    } else if (crane::holds_alternative<_call_add_carry_entry>(_popped)) {
      auto [y0, x0] = std::move(crane::get<_call_add_carry_entry>(_popped));
      _stack.pop_back();
      if (crane::holds_alternative<Positive::XI>(x0.v())) {
        const auto &[p] = crane::get<Positive::XI>(x0.v());
        if (crane::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = crane::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_carry_entry_in_XI{});
          _stack.emplace_back(_call_add_carry_entry{*q, *p});
        } else if (crane::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = crane::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_carry_entry_in_XO{});
          _stack.emplace_back(_call_add_carry_entry{*q, *p});
        } else {
          _result = Positive::xi(succ(*p));
        }
      } else if (crane::holds_alternative<Positive::XO>(x0.v())) {
        const auto &[p] = crane::get<Positive::XO>(x0.v());
        if (crane::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = crane::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_carry_entry_in_XI_2{});
          _stack.emplace_back(_call_add_carry_entry{*q, *p});
        } else if (crane::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = crane::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_in_XO_2{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else {
        if (crane::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = crane::get<Positive::XI>(y0.v());
          _result = Positive::xi(succ(*q));
        } else if (crane::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = crane::get<Positive::XO>(y0.v());
          _result = Positive::xo(succ(*q));
        } else {
          _result = pos_3;
        }
      }
    } else if (crane::holds_alternative<_after_add_carry_entry>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (crane::holds_alternative<_after_add>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (crane::holds_alternative<_after_add_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (crane::holds_alternative<_after_add_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (crane::holds_alternative<_after_add_carry_entry_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (crane::holds_alternative<_after_add_carry_entry_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (
                   crane::holds_alternative<_after_add_carry_entry_in_XI_2>(
                       _popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    }
  }
  return _result;
}

Positive Coq_Pos::add_carry(const Positive &x, const Positive &y) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_3 = crane::immortal(Positive::xi(Positive::xh()));
  static const auto pos_2 = crane::immortal(Positive::xo(Positive::xh()));

  // Explicit stack for the non-tail recursion of add_carry.
  struct _call {
    const Positive *y;
    const Positive *x;
  };

  struct _call_add_entry {
    Positive y0;
    Positive x0;
  };

  struct _after_add_carry {};

  struct _after_add_carry_in_XO {};

  struct _after_add_carry_in_XI {};

  struct _after_add_entry {};

  struct _after_add_carry_in_XI_2 {};

  struct _after_add_entry_in_XO {};

  struct _after_add_entry_in_XI {};

  struct _after_add_entry_in_XO_2 {};

  using _frame = std::variant<
      _call, _call_add_entry, _after_add_carry, _after_add_carry_in_XO,
      _after_add_carry_in_XI, _after_add_entry, _after_add_carry_in_XI_2,
      _after_add_entry_in_XO, _after_add_entry_in_XI, _after_add_entry_in_XO_2>;
  Positive _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&y, &x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [y_ptr, x_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const Positive &y = *y_ptr;
      const Positive &x = *x_ptr;
      if (crane::holds_alternative<Positive::XI>(x.v())) {
        const auto &[p] = crane::get<Positive::XI>(x.v());
        if (crane::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = crane::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_carry{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (crane::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = crane::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add_carry_in_XO{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xi(succ(*p));
        }
      } else if (crane::holds_alternative<Positive::XO>(x.v())) {
        const auto &[p] = crane::get<Positive::XO>(x.v());
        if (crane::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = crane::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_carry_in_XI{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (crane::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = crane::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add_entry{});
          _stack.emplace_back(_call_add_entry{*q, *p});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else {
        if (crane::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = crane::get<Positive::XI>(y.v());
          _result = Positive::xi(succ(*q));
        } else if (crane::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = crane::get<Positive::XO>(y.v());
          _result = Positive::xo(succ(*q));
        } else {
          _result = pos_3;
        }
      }
    } else if (crane::holds_alternative<_call_add_entry>(_popped)) {
      auto [y0, x0] = std::move(crane::get<_call_add_entry>(_popped));
      _stack.pop_back();
      if (crane::holds_alternative<Positive::XI>(x0.v())) {
        const auto &[p] = crane::get<Positive::XI>(x0.v());
        if (crane::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = crane::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_carry_in_XI_2{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (crane::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = crane::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_entry_in_XO{});
          _stack.emplace_back(_call_add_entry{*q, *p});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else if (crane::holds_alternative<Positive::XO>(x0.v())) {
        const auto &[p] = crane::get<Positive::XO>(x0.v());
        if (crane::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = crane::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_entry_in_XI{});
          _stack.emplace_back(_call_add_entry{*q, *p});
        } else if (crane::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = crane::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_entry_in_XO_2{});
          _stack.emplace_back(_call_add_entry{*q, *p});
        } else {
          _result = Positive::xi(*p);
        }
      } else {
        if (crane::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = crane::get<Positive::XI>(y0.v());
          _result = Positive::xo(succ(*q));
        } else if (crane::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = crane::get<Positive::XO>(y0.v());
          _result = Positive::xi(*q);
        } else {
          _result = pos_2;
        }
      }
    } else if (crane::holds_alternative<_after_add_carry>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (crane::holds_alternative<_after_add_carry_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (crane::holds_alternative<_after_add_carry_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (crane::holds_alternative<_after_add_entry>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (crane::holds_alternative<_after_add_carry_in_XI_2>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (crane::holds_alternative<_after_add_entry_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (crane::holds_alternative<_after_add_entry_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    }
  }
  return _result;
}

uint64_t Coq_Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

Positive Coq_Pos::of_succ_nat(uint64_t n) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  Positive _result = Positive::xh();
  while (_pending != 0) {
    _result = succ(_result);
    --_pending;
  }
  return _result;
}

Positive Pos::succ(const Positive &x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_2 = crane::immortal(Positive::xo(Positive::xh()));
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<Positive> _root{};
  crane::shared_box<Positive> *_write = nullptr;
  const Positive *cur_x = &x;
  while (true) {
    if (crane::holds_alternative<Positive::XI>(cur_x->v())) {
      const auto &[p] = crane::get<Positive::XI>(cur_x->v());
      auto _cell = Positive::XO(nullptr);
      Positive &_node = _write ? *(*_write = crane::shared_box<Positive>::make(
                                       std::move(_cell)))
                               : _root.emplace(std::move(_cell));
      _write = &crane::get<Positive::XO>(_node.v_mut()).a0;
      cur_x = p.get();
      continue;
    } else if (crane::holds_alternative<Positive::XO>(cur_x->v())) {
      const auto &[p] = crane::get<Positive::XO>(cur_x->v());
      auto _value = Positive::xi(*p);
      (_write ? *(*_write =
                      crane::shared_box<Positive>::make(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      auto _value = pos_2;
      (_write ? *(*_write =
                      crane::shared_box<Positive>::make(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
  }
  return std::move(*_root);
}

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

Positive Pos::of_succ_nat(uint64_t n) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  Positive _result = Positive::xh();
  while (_pending != 0) {
    _result = succ(_result);
    --_pending;
  }
  return _result;
}

N BinNat::add(N n, N m) {
  if (crane::holds_alternative<N::N0>(n.v())) {
    return m;
  } else {
    const auto &[p] = crane::get<N::Npos>(n.v());
    // Reuse the matched cell in place when this is its only owner; otherwise
    // rebuild.
    if (m.v().index() == 1) {
      if (m.v().unique()) {
        Positive q = std::move(crane::get<N::Npos>(m.v_mut()).a0);
        return N::npos_crane_reuse(std::move(m), Coq_Pos::add(p, q));
      }
      if (crane::holds_alternative<N::N0>(m.v())) {
        return n;
      } else {
        const auto &[q] = crane::get<N::Npos>(m.v());
        return N::npos(Coq_Pos::add(p, q));
      }
    } else {
      if (crane::holds_alternative<N::N0>(m.v())) {
        return n;
      } else {
        const auto &[q] = crane::get<N::Npos>(m.v());
        return N::npos(Coq_Pos::add(p, q));
      }
    }
  }
}

uint64_t BinNat::to_nat(const N &a0) {
  if (crane::holds_alternative<N::N0>(a0.v())) {
    return 0;
  } else {
    const auto &[p] = crane::get<N::Npos>(a0.v());
    return Pos::to_nat(p);
  }
}

N BinNat::of_nat(uint64_t n) {
  if (n == 0) {
    return N::n0();
  }
  uint64_t n_ = n - 1;
  return N::npos(Pos::of_succ_nat(n_));
}

uint64_t PosAddLoopifyReuseShared::pos_add(uint64_t x, uint64_t y) {
  return Coq_Pos::to_nat(
      Coq_Pos::add(Coq_Pos::of_succ_nat(x), Coq_Pos::of_succ_nat(y)));
}

uint64_t PosAddLoopifyReuseShared::pos_add_carry(uint64_t x, uint64_t y) {
  return Coq_Pos::to_nat(
      Coq_Pos::add_carry(Coq_Pos::of_succ_nat(x), Coq_Pos::of_succ_nat(y)));
}

uint64_t PosAddLoopifyReuseShared::n_add(uint64_t x, uint64_t y) {
  return BinNat::to_nat(BinNat::add(BinNat::of_nat(x), BinNat::of_nat(y)));
}
