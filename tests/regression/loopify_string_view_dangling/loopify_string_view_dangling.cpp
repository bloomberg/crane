#include "loopify_string_view_dangling.h"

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

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Pos::to_nat(p);
  } else {
    return 0;
  }
}

Z BinInt::of_nat(uint64_t n) {
  if (n == 0) {
    return Z::z0();
  }
  uint64_t n0 = n - 1;
  return Z::zpos(Pos::of_succ_nat(n0));
}

Z IntDef::double_(const Z &x) {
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

Z IntDef::succ_double(const Z &x) {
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

uint64_t LoopifyStringViewDangling::i2n(int64_t i) {
  return BinInt::to_nat(Uint63Axioms::to_Z(i));
}

int64_t LoopifyStringViewDangling::n2i(uint64_t n) {
  return Uint63Axioms::of_Z(BinInt::of_nat(n));
}

uint64_t LoopifyStringViewDangling::drop_each(const List<bool> &l,
                                              std::string_view s) {
  // Tail recursion as a loop.
  std::string cur_s = std::string{s};
  const List<bool> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<bool>::Nil>(cur_l->v())) {
      auto _once1 = n2i(0);
      return i2n(static_cast<int64_t>(std::string_view{cur_s}.size())) * 1000 +
             i2n(static_cast<int64_t>(static_cast<std::size_t>(_once1) <
                                      std::string_view{cur_s}.size()
                                          ? static_cast<unsigned char>(
                                                std::string_view{cur_s}[
                                                    static_cast<std::size_t>(
                                                        _once1)])
                                          : 0));
    } else {
      const auto &[_, r] = std::get<List<bool>::Cons>(cur_l->v());
      auto _once2 = n2i(1);
      cur_s = static_cast<std::size_t>(_once2) <=
              std::string_view{cur_s}.size() ? std::string(std::string_view{
                                                   cur_s}.substr(
                                                   static_cast<std::size_t>(
                                                       _once2),
                                                   static_cast<std::size_t>(
                                                       n2i(100))))
                                             : std::string();
      cur_l = r.get();
    }
  }
}

bool Uint63Axioms::is_zero(int64_t i) { return i == INT64_C(0); }

bool Uint63Axioms::is_even(int64_t i) { return is_zero(i & INT64_C(1)); }

Z Uint63Axioms::to_Z_rec(uint64_t n, int64_t i) {
  // Explicit stack for the non-tail recursion of to_Z_rec.
  struct _call {
    int64_t i;
    uint64_t n;
  };

  struct _after_to_Z_rec {};

  struct _after_to_Z_rec_in_false {};

  using _frame = std::variant<_call, _after_to_Z_rec, _after_to_Z_rec_in_false>;
  Z _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{i, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [i, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = Z::z0();
      } else {
        uint64_t n0 = n - 1;
        if (is_even(i)) {
          _stack.emplace_back(_after_to_Z_rec{});
        } else {
          _stack.emplace_back(_after_to_Z_rec_in_false{});
        }
        _stack.emplace_back(
            _call{static_cast<int64_t>(static_cast<uint64_t>(i) >> 1), n0});
      }
    } else if (std::holds_alternative<_after_to_Z_rec>(_popped)) {
      _stack.pop_back();
      _result = IntDef::double_(_result);
    } else {
      _stack.pop_back();
      _result = IntDef::succ_double(_result);
    }
  }
  return _result;
}

Z Uint63Axioms::to_Z(int64_t i) { return to_Z_rec(size, i); }

int64_t Uint63Axioms::of_pos_rec(uint64_t n, const Positive &p) {
  // Explicit stack for the non-tail recursion of of_pos_rec.
  struct _call {
    const Positive *p;
    uint64_t n;
  };

  struct _after_of_pos_rec {};

  struct _after_of_pos_rec_in_XO {};

  using _frame =
      std::variant<_call, _after_of_pos_rec, _after_of_pos_rec_in_XO>;
  int64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&p, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [p_ptr, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Positive &p = *p_ptr;
      if (n == 0) {
        _result = INT64_C(0);
      } else {
        uint64_t n0 = n - 1;
        if (std::holds_alternative<Positive::XI>(p.v())) {
          const auto &[p0] = std::get<Positive::XI>(p.v());
          _stack.emplace_back(_after_of_pos_rec{});
          _stack.emplace_back(_call{p0.get(), n0});
        } else if (std::holds_alternative<Positive::XO>(p.v())) {
          const auto &[p0] = std::get<Positive::XO>(p.v());
          _stack.emplace_back(_after_of_pos_rec_in_XO{});
          _stack.emplace_back(_call{p0.get(), n0});
        } else {
          _result = INT64_C(1);
        }
      }
    } else if (std::holds_alternative<_after_of_pos_rec>(_popped)) {
      _stack.pop_back();
      _result = static_cast<int64_t>((static_cast<uint64_t>(_result) << 1) &
                                     UINT64_C(9223372036854775807)) |
                INT64_C(1);
    } else {
      _stack.pop_back();
      _result = static_cast<int64_t>((static_cast<uint64_t>(_result) << 1) &
                                     UINT64_C(9223372036854775807));
    }
  }
  return _result;
}

int64_t Uint63Axioms::of_pos(const Positive &p) { return of_pos_rec(size, p); }

int64_t Uint63Axioms::of_Z(const Z &z) {
  if (std::holds_alternative<Z::Z0>(z.v())) {
    return INT64_C(0);
  } else if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return of_pos(p);
  } else {
    const auto &[p] = std::get<Z::Zneg>(z.v());
    return static_cast<int64_t>((0 - static_cast<uint64_t>(of_pos(p))) &
                                UINT64_C(9223372036854775807));
  }
}
