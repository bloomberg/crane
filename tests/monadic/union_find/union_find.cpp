#include "union_find.h"

bool Coq_Pos::eq_dec(const Positive &p, const Positive &x0) {
  // Explicit stack for the non-tail recursion of eq_dec.
  struct _call {
    const Positive *x0;
    const Positive *p;
  };

  struct _after_eq_dec {};

  struct _after_eq_dec_in_XO {};

  using _frame = std::variant<_call, _after_eq_dec, _after_eq_dec_in_XO>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x0, &p});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x0_ptr, p_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Positive &x0 = *x0_ptr;
      const Positive &p = *p_ptr;
      if (std::holds_alternative<Positive::XI>(p.v())) {
        const auto &[p0] = std::get<Positive::XI>(p.v());
        if (std::holds_alternative<Positive::XI>(x0.v())) {
          const auto &[p1] = std::get<Positive::XI>(x0.v());
          _stack.emplace_back(_after_eq_dec{});
          _stack.emplace_back(_call{p1.get(), p0.get()});
        } else {
          _result = false;
        }
      } else if (std::holds_alternative<Positive::XO>(p.v())) {
        const auto &[p0] = std::get<Positive::XO>(p.v());
        if (std::holds_alternative<Positive::XO>(x0.v())) {
          const auto &[p1] = std::get<Positive::XO>(x0.v());
          _stack.emplace_back(_after_eq_dec_in_XO{});
          _stack.emplace_back(_call{p1.get(), p0.get()});
        } else {
          _result = false;
        }
      } else {
        if (std::holds_alternative<Positive::XH>(x0.v())) {
          _result = true;
        } else {
          _result = false;
        }
      }
    } else if (std::holds_alternative<_after_eq_dec>(_popped)) {
      _stack.pop_back();
      if (_result) {
        _result = true;
      } else {
        _result = false;
      }
    } else {
      _stack.pop_back();
      if (_result) {
        _result = true;
      } else {
        _result = false;
      }
    }
  }
  return _result;
}

Positive Pos::succ(const Positive &x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<Positive> _root{};
  std::shared_ptr<Positive> *_write = nullptr;
  const Positive *cur_x = &x;
  while (true) {
    if (std::holds_alternative<Positive::XI>(cur_x->v())) {
      const auto &[p] = std::get<Positive::XI>(cur_x->v());
      auto _cell = Positive::XO(nullptr);
      Positive &_node =
          _write ? *(*_write = std::make_shared<Positive>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Positive::XO>(_node.v_mut()).a0;
      cur_x = p.get();
      continue;
    } else if (std::holds_alternative<Positive::XO>(cur_x->v())) {
      const auto &[p] = std::get<Positive::XO>(cur_x->v());
      auto _value = Positive::xi(crane::shared_child(p));
      (_write ? *(*_write = std::make_shared<Positive>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      auto _value = Positive::xo(Positive::xh());
      (_write ? *(*_write = std::make_shared<Positive>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
  }
  return std::move(*_root);
}

Positive Pos::add(const Positive &x, const Positive &y) {
  // Explicit stack for the non-tail recursion of add.
  struct _call {
    const Positive *y;
    const Positive *x;
  };

  struct _call_add_carry_entry {
    const Positive *y0;
    const Positive *x0;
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
    if (std::holds_alternative<_call>(_popped)) {
      auto [y_ptr, x_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Positive &y = *y_ptr;
      const Positive &x = *x_ptr;
      if (std::holds_alternative<Positive::XI>(x.v())) {
        const auto &[p] = std::get<Positive::XI>(x.v());
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_carry_entry{});
          _stack.emplace_back(_call_add_carry_entry{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else if (std::holds_alternative<Positive::XO>(x.v())) {
        const auto &[p] = std::get<Positive::XO>(x.v());
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_in_XI{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add_in_XO{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xi(crane::shared_child(p));
        }
      } else {
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _result = Positive::xo(succ(*q));
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _result = Positive::xi(crane::shared_child(q));
        } else {
          _result = Positive::xo(Positive::xh());
        }
      }
    } else if (std::holds_alternative<_call_add_carry_entry>(_popped)) {
      auto [y0_ptr, x0_ptr] =
          std::move(std::get<_call_add_carry_entry>(_popped));
      _stack.pop_back();
      const Positive &y0 = *y0_ptr;
      const Positive &x0 = *x0_ptr;
      if (std::holds_alternative<Positive::XI>(x0.v())) {
        const auto &[p] = std::get<Positive::XI>(x0.v());
        if (std::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = std::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_carry_entry_in_XI{});
          _stack.emplace_back(_call_add_carry_entry{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = std::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_carry_entry_in_XO{});
          _stack.emplace_back(_call_add_carry_entry{q.get(), p.get()});
        } else {
          _result = Positive::xi(succ(*p));
        }
      } else if (std::holds_alternative<Positive::XO>(x0.v())) {
        const auto &[p] = std::get<Positive::XO>(x0.v());
        if (std::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = std::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_carry_entry_in_XI_2{});
          _stack.emplace_back(_call_add_carry_entry{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = std::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_in_XO_2{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else {
        if (std::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = std::get<Positive::XI>(y0.v());
          _result = Positive::xi(succ(*q));
        } else if (std::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = std::get<Positive::XO>(y0.v());
          _result = Positive::xo(succ(*q));
        } else {
          _result = Positive::xi(Positive::xh());
        }
      }
    } else if (std::holds_alternative<_after_add_carry_entry>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (std::holds_alternative<_after_add>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (std::holds_alternative<_after_add_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (std::holds_alternative<_after_add_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (std::holds_alternative<_after_add_carry_entry_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (std::holds_alternative<_after_add_carry_entry_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (std::holds_alternative<_after_add_carry_entry_in_XI_2>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    }
  }
  return _result;
}

Positive Pos::add_carry(const Positive &x, const Positive &y) {
  // Explicit stack for the non-tail recursion of add_carry.
  struct _call {
    const Positive *y;
    const Positive *x;
  };

  struct _call_add_entry {
    const Positive *y0;
    const Positive *x0;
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
    if (std::holds_alternative<_call>(_popped)) {
      auto [y_ptr, x_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Positive &y = *y_ptr;
      const Positive &x = *x_ptr;
      if (std::holds_alternative<Positive::XI>(x.v())) {
        const auto &[p] = std::get<Positive::XI>(x.v());
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_carry{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add_carry_in_XO{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Positive::xi(succ(*p));
        }
      } else if (std::holds_alternative<Positive::XO>(x.v())) {
        const auto &[p] = std::get<Positive::XO>(x.v());
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_add_carry_in_XI{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_add_entry{});
          _stack.emplace_back(_call_add_entry{q.get(), p.get()});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else {
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _result = Positive::xi(succ(*q));
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _result = Positive::xo(succ(*q));
        } else {
          _result = Positive::xi(Positive::xh());
        }
      }
    } else if (std::holds_alternative<_call_add_entry>(_popped)) {
      auto [y0_ptr, x0_ptr] = std::move(std::get<_call_add_entry>(_popped));
      _stack.pop_back();
      const Positive &y0 = *y0_ptr;
      const Positive &x0 = *x0_ptr;
      if (std::holds_alternative<Positive::XI>(x0.v())) {
        const auto &[p] = std::get<Positive::XI>(x0.v());
        if (std::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = std::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_carry_in_XI_2{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = std::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_entry_in_XO{});
          _stack.emplace_back(_call_add_entry{q.get(), p.get()});
        } else {
          _result = Positive::xo(succ(*p));
        }
      } else if (std::holds_alternative<Positive::XO>(x0.v())) {
        const auto &[p] = std::get<Positive::XO>(x0.v());
        if (std::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = std::get<Positive::XI>(y0.v());
          _stack.emplace_back(_after_add_entry_in_XI{});
          _stack.emplace_back(_call_add_entry{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = std::get<Positive::XO>(y0.v());
          _stack.emplace_back(_after_add_entry_in_XO_2{});
          _stack.emplace_back(_call_add_entry{q.get(), p.get()});
        } else {
          _result = Positive::xi(crane::shared_child(p));
        }
      } else {
        if (std::holds_alternative<Positive::XI>(y0.v())) {
          const auto &[q] = std::get<Positive::XI>(y0.v());
          _result = Positive::xo(succ(*q));
        } else if (std::holds_alternative<Positive::XO>(y0.v())) {
          const auto &[q] = std::get<Positive::XO>(y0.v());
          _result = Positive::xi(crane::shared_child(q));
        } else {
          _result = Positive::xo(Positive::xh());
        }
      }
    } else if (std::holds_alternative<_after_add_carry>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (std::holds_alternative<_after_add_carry_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (std::holds_alternative<_after_add_carry_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (std::holds_alternative<_after_add_entry>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (std::holds_alternative<_after_add_carry_in_XI_2>(_popped)) {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    } else if (std::holds_alternative<_after_add_entry_in_XO>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else if (std::holds_alternative<_after_add_entry_in_XI>(_popped)) {
      _stack.pop_back();
      _result = Positive::xi(std::move(_result));
    } else {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    }
  }
  return _result;
}

Positive Pos::pred_double(const Positive &x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<Positive> _root{};
  std::shared_ptr<Positive> *_write = nullptr;
  const Positive *cur_x = &x;
  while (true) {
    if (std::holds_alternative<Positive::XI>(cur_x->v())) {
      const auto &[p] = std::get<Positive::XI>(cur_x->v());
      auto _value = Positive::xi(Positive::xo(crane::shared_child(p)));
      (_write ? *(*_write = std::make_shared<Positive>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Positive::XO>(cur_x->v())) {
      const auto &[p] = std::get<Positive::XO>(cur_x->v());
      auto _cell = Positive::XI(nullptr);
      Positive &_node =
          _write ? *(*_write = std::make_shared<Positive>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Positive::XI>(_node.v_mut()).a0;
      cur_x = p.get();
      continue;
    } else {
      auto _value = Positive::xh();
      (_write ? *(*_write = std::make_shared<Positive>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
  }
  return std::move(*_root);
}

Positive Pos::mul(const Positive &x, Positive y) {
  // Explicit stack for the non-tail recursion of mul.
  struct _call {
    const Positive *x;
  };

  struct _after_mul {};

  struct _after_mul_in_XO {};

  using _frame = std::variant<_call, _after_mul, _after_mul_in_XO>;
  Positive _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Positive &x = *x_ptr;
      if (std::holds_alternative<Positive::XI>(x.v())) {
        const auto &[p] = std::get<Positive::XI>(x.v());
        _stack.emplace_back(_after_mul{});
        _stack.emplace_back(_call{p.get()});
      } else if (std::holds_alternative<Positive::XO>(x.v())) {
        const auto &[p] = std::get<Positive::XO>(x.v());
        _stack.emplace_back(_after_mul_in_XO{});
        _stack.emplace_back(_call{p.get()});
      } else {
        _result = y;
      }
    } else if (std::holds_alternative<_after_mul>(_popped)) {
      _stack.pop_back();
      _result = add(y, Positive::xo(std::move(_result)));
    } else {
      _stack.pop_back();
      _result = Positive::xo(std::move(_result));
    }
  }
  return _result;
}

Comparison Pos::compare_cont(Comparison r, const Positive &x,
                             const Positive &y) {
  // Tail recursion as a loop.
  const Positive *cur_y = &y;
  const Positive *cur_x = &x;
  while (true) {
    if (std::holds_alternative<Positive::XI>(cur_x->v())) {
      const auto &[p] = std::get<Positive::XI>(cur_x->v());
      if (std::holds_alternative<Positive::XI>(cur_y->v())) {
        const auto &[q] = std::get<Positive::XI>(cur_y->v());
        cur_y = q.get();
        cur_x = p.get();
      } else if (std::holds_alternative<Positive::XO>(cur_y->v())) {
        const auto &[q] = std::get<Positive::XO>(cur_y->v());
        cur_y = q.get();
        cur_x = p.get();
        r = Comparison::GT;
      } else {
        return Comparison::GT;
      }
    } else if (std::holds_alternative<Positive::XO>(cur_x->v())) {
      const auto &[p] = std::get<Positive::XO>(cur_x->v());
      if (std::holds_alternative<Positive::XI>(cur_y->v())) {
        const auto &[q] = std::get<Positive::XI>(cur_y->v());
        cur_y = q.get();
        cur_x = p.get();
        r = Comparison::LT;
      } else if (std::holds_alternative<Positive::XO>(cur_y->v())) {
        const auto &[q] = std::get<Positive::XO>(cur_y->v());
        cur_y = q.get();
        cur_x = p.get();
      } else {
        return Comparison::GT;
      }
    } else {
      if (std::holds_alternative<Positive::XH>(cur_y->v())) {
        return r;
      } else {
        return Comparison::LT;
      }
    }
  }
}

Comparison Pos::compare(const Positive &x, const Positive &y) {
  return compare_cont(Comparison::EQ, x, y);
}

bool Pos::eqb(const Positive &p, const Positive &q) {
  // Tail recursion as a loop.
  const Positive *cur_q = &q;
  const Positive *cur_p = &p;
  while (true) {
    if (std::holds_alternative<Positive::XI>(cur_p->v())) {
      const auto &[p0] = std::get<Positive::XI>(cur_p->v());
      if (std::holds_alternative<Positive::XI>(cur_q->v())) {
        const auto &[q0] = std::get<Positive::XI>(cur_q->v());
        cur_q = q0.get();
        cur_p = p0.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Positive::XO>(cur_p->v())) {
      const auto &[p0] = std::get<Positive::XO>(cur_p->v());
      if (std::holds_alternative<Positive::XO>(cur_q->v())) {
        const auto &[q0] = std::get<Positive::XO>(cur_q->v());
        cur_q = q0.get();
        cur_p = p0.get();
      } else {
        return false;
      }
    } else {
      if (std::holds_alternative<Positive::XH>(cur_q->v())) {
        return true;
      } else {
        return false;
      }
    }
  }
}

Z BinInt::double_(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Positive::xo(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Positive::xo(p));
  }
}

Z BinInt::succ_double(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::zpos(Positive::xh());
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Positive::xi(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Pos::pred_double(p));
  }
}

Z BinInt::pred_double(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::zneg(Positive::xh());
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Pos::pred_double(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Positive::xi(p));
  }
}

Z BinInt::pos_sub(const Positive &x, const Positive &y) {
  // Explicit stack for the non-tail recursion of pos_sub.
  struct _call {
    const Positive *y;
    const Positive *x;
  };

  struct _after_pos_sub {};

  struct _after_pos_sub_in_XO {};

  struct _after_pos_sub_in_XI {};

  struct _after_pos_sub_in_XO_2 {};

  using _frame = std::variant<_call, _after_pos_sub, _after_pos_sub_in_XO,
                              _after_pos_sub_in_XI, _after_pos_sub_in_XO_2>;
  Z _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&y, &x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [y_ptr, x_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Positive &y = *y_ptr;
      const Positive &x = *x_ptr;
      if (std::holds_alternative<Positive::XI>(x.v())) {
        const auto &[p] = std::get<Positive::XI>(x.v());
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_pos_sub{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_pos_sub_in_XO{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Z::zpos(Positive::xo(crane::shared_child(p)));
        }
      } else if (std::holds_alternative<Positive::XO>(x.v())) {
        const auto &[p] = std::get<Positive::XO>(x.v());
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _stack.emplace_back(_after_pos_sub_in_XI{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _stack.emplace_back(_after_pos_sub_in_XO_2{});
          _stack.emplace_back(_call{q.get(), p.get()});
        } else {
          _result = Z::zpos(Pos::pred_double(*p));
        }
      } else {
        if (std::holds_alternative<Positive::XI>(y.v())) {
          const auto &[q] = std::get<Positive::XI>(y.v());
          _result = Z::zneg(Positive::xo(crane::shared_child(q)));
        } else if (std::holds_alternative<Positive::XO>(y.v())) {
          const auto &[q] = std::get<Positive::XO>(y.v());
          _result = Z::zneg(Pos::pred_double(*q));
        } else {
          _result = Z::z0();
        }
      }
    } else if (std::holds_alternative<_after_pos_sub>(_popped)) {
      _stack.pop_back();
      _result = double_(_result);
    } else if (std::holds_alternative<_after_pos_sub_in_XO>(_popped)) {
      _stack.pop_back();
      _result = succ_double(_result);
    } else if (std::holds_alternative<_after_pos_sub_in_XI>(_popped)) {
      _stack.pop_back();
      _result = pred_double(_result);
    } else {
      _stack.pop_back();
      _result = double_(_result);
    }
  }
  return _result;
}

Z BinInt::add(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return y;
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x_] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return x;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Z::zpos(Pos::add(x_, y_));
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return pos_sub(x_, y_);
    }
  } else {
    const auto &[x_] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return x;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return pos_sub(y_, x_);
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Z::zneg(Pos::add(x_, y_));
    }
  }
}

Z BinInt::opp(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x0] = std::get<Z::Zpos>(x.v());
    return Z::zneg(x0);
  } else {
    const auto &[x0] = std::get<Z::Zneg>(x.v());
    return Z::zpos(x0);
  }
}

Z BinInt::sub(const Z &m, const Z &n) { return add(m, opp(n)); }

Z BinInt::mul(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x_] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return Z::z0();
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Z::zpos(Pos::mul(x_, y_));
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Z::zneg(Pos::mul(x_, y_));
    }
  } else {
    const auto &[x_] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return Z::z0();
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Z::zneg(Pos::mul(x_, y_));
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Z::zpos(Pos::mul(x_, y_));
    }
  }
}

Comparison BinInt::compare(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return Comparison::EQ;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      return Comparison::LT;
    } else {
      return Comparison::GT;
    }
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x_] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Pos::compare(x_, y_);
    } else {
      return Comparison::GT;
    }
  } else {
    const auto &[x_] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Zneg>(y.v())) {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Datatypes::CompOpp(Pos::compare(x_, y_));
    } else {
      return Comparison::LT;
    }
  }
}

bool BinInt::leb(const Z &x, const Z &y) {
  switch (compare(x, y)) {
  case Comparison::GT: {
    return false;
  }
  default: {
    return true;
  }
  }
}

bool BinInt::ltb(const Z &x, const Z &y) {
  switch (compare(x, y)) {
  case Comparison::LT: {
    return true;
  }
  default: {
    return false;
  }
  }
}

bool BinInt::eqb(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return true;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[q] = std::get<Z::Zpos>(y.v());
      return Pos::eqb(p, q);
    } else {
      return false;
    }
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Zneg>(y.v())) {
      const auto &[q] = std::get<Z::Zneg>(y.v());
      return Pos::eqb(p, q);
    } else {
      return false;
    }
  }
}

Z BinInt::max(Z n, Z m) {
  switch (compare(n, m)) {
  case Comparison::LT: {
    return m;
  }
  default: {
    return n;
  }
  }
}

bool BinInt::eq_dec(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return true;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[p0] = std::get<Z::Zpos>(y.v());
      if (Coq_Pos::eq_dec(p, p0)) {
        return true;
      }
      return false;
    } else {
      return false;
    }
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Zneg>(y.v())) {
      const auto &[p0] = std::get<Z::Zneg>(y.v());
      if (Coq_Pos::eq_dec(p, p0)) {
        return true;
      }
      return false;
    } else {
      return false;
    }
  }
}

Compare<uint64_t> Nat_as_OT::compare(uint64_t x, uint64_t y) {
  switch ((x < y ? Comparison::LT
                 : (y < x ? Comparison::GT : Comparison::EQ))) {
  case Comparison::EQ: {
    return Compare<uint64_t>::eq();
  }
  case Comparison::LT: {
    return Compare<uint64_t>::lt();
  }
  case Comparison::GT: {
    return Compare<uint64_t>::gt();
  }
  default:
    std::unreachable();
  }
}

bool Nat_as_OT::eq_dec(uint64_t n, uint64_t m) { return n == m; }

Z Z_as_Int::add(const Z &x, const Z &y) { return BinInt::add(x, y); }

Z Z_as_Int::opp(const Z &x) { return BinInt::opp(x); }

Z Z_as_Int::sub(const Z &m, const Z &n) { return BinInt::sub(m, n); }

Z Z_as_Int::mul(const Z &x, const Z &y) { return BinInt::mul(x, y); }

Z Z_as_Int::max(Z n, Z m) { return BinInt::max(std::move(n), std::move(m)); }

bool Z_as_Int::eqb(const Z &x, const Z &y) { return BinInt::eqb(x, y); }

bool Z_as_Int::ltb(const Z &x, const Z &y) { return BinInt::ltb(x, y); }

bool Z_as_Int::leb(const Z &x, const Z &y) { return BinInt::leb(x, y); }

bool Z_as_Int::eq_dec(const Z &x, const Z &y) { return BinInt::eq_dec(x, y); }

bool Z_as_Int::gt_le_dec(const Z &i, const Z &j) {
  bool b = BinInt::ltb(j, i);
  if (b) {
    return true;
  }
  return false;
}

bool Z_as_Int::ge_lt_dec(const Z &i, const Z &j) {
  bool b = BinInt::ltb(i, j);
  if (b) {
    return false;
  }
  return true;
}

Z Z_as_Int::i2z(Z n) { return n; }

void init_ST(std::span<std::pair<uint64_t, uint64_t>> a, uint64_t n,
             uint64_t i) {
  // Tail recursion as a loop.
  while (i < n) {
    a[i] = std::make_pair(i, UINT64_C(0));
    ++i;
  }
}

std::shared_ptr<std::vector<node>> make_ST(uint64_t n) {
  std::shared_ptr<std::vector<node>> a =
      std::make_shared<std::vector<std::pair<uint64_t, uint64_t>>>(
          static_cast<std::size_t>(n),
          std::make_pair(UINT64_C(0), UINT64_C(0)));
  init_ST(*a, n, 0);
  return a;
}

uint64_t find_ST(std::span<std::pair<uint64_t, uint64_t>> a, uint64_t fuel,
                 uint64_t x) {
  // Explicit stack for the non-tail recursion of find_ST.
  struct _call {
    uint64_t x;
    uint64_t fuel;
  };

  struct _after_find_ST {
    uint64_t x;
    uint64_t k;
  };

  using _frame = std::variant<_call, _after_find_ST>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{x, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = x;
      } else {
        uint64_t fuel_ = fuel - 1;
        auto [p, k] = a[x];
        if (p == x) {
          _result = x;
        } else {
          _stack.emplace_back(_after_find_ST{x, k});
          _stack.emplace_back(_call{p, fuel_});
        }
      }
    } else {
      auto [x, k] = std::move(std::get<_after_find_ST>(_popped));
      _stack.pop_back();
      a[x] = std::make_pair(_result, k);
    }
  }
  return _result;
}

void union_ST(uint64_t n, std::span<std::pair<uint64_t, uint64_t>> a,
              uint64_t x, uint64_t y) {
  uint64_t rx = find_ST(a, n, x);
  uint64_t ry = find_ST(a, n, y);
  if (rx == ry) {
    return;
  }
  auto [_, kx] = a[rx];
  auto [_, ky] = a[ry];
  if (kx < ky) {
    a[rx] = std::make_pair(ry, kx);
  } else if (ky < kx) {
    a[ry] = std::make_pair(rx, ky);
  } else {
    a[ry] = std::make_pair(rx, ky);
    a[rx] = std::make_pair(rx, kx + 1);
  }
}

bool same_ST(uint64_t n, std::span<std::pair<uint64_t, uint64_t>> a, uint64_t x,
             uint64_t y) {
  uint64_t rx = find_ST(a, n, x);
  uint64_t ry = find_ST(a, n, y);
  return rx == ry;
}

List<bool> run_ST(uint64_t n, std::span<std::pair<uint64_t, uint64_t>> a,
                  const List<Op> &ops) {
  // Explicit stack for the non-tail recursion of run_ST.
  struct _call {
    const List<Op> *ops;
  };

  struct _after_run_ST {
    bool b;
  };

  using _frame = std::variant<_call, _after_run_ST>;
  List<bool> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ops});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ops_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<Op> &ops = *ops_ptr;
      if (std::holds_alternative<List<Op>::Nil>(ops.v())) {
        _result = List<bool>::nil();
      } else {
        const auto &[o, ops_] = std::get<List<Op>::Cons>(ops.v());
        if (std::holds_alternative<Op::Union>(o.v())) {
          const auto &[x, y] = std::get<Op::Union>(o.v());
          union_ST(n, a, x, y);
          _stack.emplace_back(_call{ops_.get()});
        } else {
          const auto &[x, y] = std::get<Op::Same>(o.v());
          bool b = same_ST(n, a, x, y);
          _stack.emplace_back(_after_run_ST{b});
          _stack.emplace_back(_call{ops_.get()});
        }
      }
    } else {
      auto [b] = std::move(std::get<_after_run_ST>(_popped));
      _stack.pop_back();
      List<bool> bs = std::move(_result);
      _result = List<bool>::cons(b, std::move(bs));
    }
  }
  return _result;
}

List<bool> union_find_ST(uint64_t n, const List<Op> &ops) {
  std::shared_ptr<std::vector<std::pair<uint64_t, uint64_t>>> a = make_ST(n);
  return run_ST(n, *a, ops);
}

node get(const NatMap::bst<std::pair<uint64_t, uint64_t>> &s, uint64_t x) {
  auto _cs = NatMap::find<node>(x, s);
  if (_cs.has_value()) {
    const std::pair<uint64_t, uint64_t> &nd = *_cs;
    return nd;
  }
  return std::make_pair(x, UINT64_C(0));
}

std::pair<uint64_t, uf>
find_fun(uint64_t fuel, const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
         uint64_t x) {
  // Explicit stack for the non-tail recursion of find_fun.
  struct _call {
    uint64_t x;
    uint64_t fuel;
  };

  struct _after_find_fun {
    uint64_t x;
    uint64_t k;
  };

  using _frame = std::variant<_call, _after_find_fun>;
  std::pair<uint64_t, uf> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{x, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = std::make_pair(x, s);
      } else {
        uint64_t fuel_ = fuel - 1;
        auto [p, k] = get(s, x);
        if (p == x) {
          _result = std::make_pair(x, s);
        } else {
          _stack.emplace_back(_after_find_fun{x, k});
          _stack.emplace_back(_call{p, fuel_});
        }
      }
    } else {
      auto [x, k] = std::move(std::get<_after_find_fun>(_popped));
      _stack.pop_back();
      auto [r, s_] = std::move(_result);
      _result = std::make_pair(r, NatMap::add<std::pair<uint64_t, uint64_t>>(
                                      x, std::make_pair(r, k), std::move(s_)));
    }
  }
  return _result;
}

uf union_fun(uint64_t n, const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
             uint64_t x, uint64_t y) {
  auto [rx, s0] = find_fun(n, s, x);
  auto [ry, s1] = find_fun(n, s0, y);
  if (rx == ry) {
    return std::move(s1);
  }
  auto [_, kx] = get(s1, rx);
  auto [_, ky] = get(s1, ry);
  if (kx < ky) {
    return NatMap::add<std::pair<uint64_t, uint64_t>>(
        rx, std::make_pair(ry, kx), std::move(s1));
  }
  if (ky < kx) {
    return NatMap::add<std::pair<uint64_t, uint64_t>>(
        ry, std::make_pair(rx, ky), std::move(s1));
  }
  return NatMap::add<std::pair<uint64_t, uint64_t>>(
      rx, std::make_pair(rx, kx + 1),
      NatMap::add<std::pair<uint64_t, uint64_t>>(ry, std::make_pair(rx, ky),
                                                 std::move(s1)));
}

std::pair<bool, uf>
same_fun(uint64_t n, const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
         uint64_t x, uint64_t y) {
  auto [rx, s0] = find_fun(n, s, x);
  auto [ry, s1] = find_fun(n, s0, y);
  return std::make_pair(rx == ry, std::move(s1));
}

List<bool> run_fun(uint64_t n,
                   const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
                   const List<Op> &ops) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<bool>> _root{};
  std::shared_ptr<List<bool>> *_write = nullptr;
  const List<Op> *cur_ops = &ops;
  NatMap::bst<std::pair<uint64_t, uint64_t>> cur_s = s;
  while (true) {
    if (std::holds_alternative<List<Op>::Nil>(cur_ops->v())) {
      auto _value = List<bool>::nil();
      (_write ? *(*_write = std::make_shared<List<bool>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[o, ops_] = std::get<List<Op>::Cons>(cur_ops->v());
      if (std::holds_alternative<Op::Union>(o.v())) {
        const auto &[x, y] = std::get<Op::Union>(o.v());
        cur_ops = ops_.get();
        cur_s = union_fun(n, cur_s, x, y);
        continue;
      } else {
        const auto &[x, y] = std::get<Op::Same>(o.v());
        auto [b, s0] = same_fun(n, cur_s, x, y);
        auto _cell = List<bool>::Cons(b, nullptr);
        List<bool> &_node =
            _write ? *(*_write = std::make_shared<List<bool>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<bool>::Cons>(_node.v_mut()).l;
        cur_ops = ops_.get();
        cur_s = std::move(s0);
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<bool> UnionFind::union_find_ST(uint64_t n, const List<Op> &ops) {
  return ::union_find_ST(n, ops);
}

List<bool> UnionFind::union_find_fun(uint64_t n, const List<Op> &ops) {
  return run_fun(n, empty_uf, ops);
}

Comparison Datatypes::CompOpp(Comparison r) {
  switch (r) {
  case Comparison::EQ: {
    return Comparison::EQ;
  }
  case Comparison::LT: {
    return Comparison::GT;
  }
  case Comparison::GT: {
    return Comparison::LT;
  }
  default:
    std::unreachable();
  }
}
