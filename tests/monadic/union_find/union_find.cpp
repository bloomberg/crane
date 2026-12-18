#include "union_find.h"

Uint Little::succ(const Uint &d) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<Uint> _root{};
  std::shared_ptr<Uint> *_write = nullptr;
  const Uint *cur_d = &d;
  while (true) {
    if (std::holds_alternative<Uint::Nil>(cur_d->v())) {
      auto _value = Uint::d1(Uint::nil());
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D0>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D0>(cur_d->v());
      auto _value = Uint::d1(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D1>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D1>(cur_d->v());
      auto _value = Uint::d2(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D2>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D2>(cur_d->v());
      auto _value = Uint::d3(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D3>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D3>(cur_d->v());
      auto _value = Uint::d4(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D4>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D4>(cur_d->v());
      auto _value = Uint::d5(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D5>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D5>(cur_d->v());
      auto _value = Uint::d6(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D6>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D6>(cur_d->v());
      auto _value = Uint::d7(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D7>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D7>(cur_d->v());
      auto _value = Uint::d8(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint::D8>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D8>(cur_d->v());
      auto _value = Uint::d9(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[d0] = std::get<Uint::D9>(cur_d->v());
      auto _cell = Uint::D0(nullptr);
      Uint &_node =
          _write ? *(*_write = std::make_shared<Uint>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Uint::D0>(_node.v_mut()).a0;
      cur_d = d0.get();
    }
  }
  return std::move(*_root);
}

Uint0 Coq_Little::succ(const Uint0 &d) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<Uint0> _root{};
  std::shared_ptr<Uint0> *_write = nullptr;
  const Uint0 *cur_d = &d;
  while (true) {
    if (std::holds_alternative<Uint0::Nil0>(cur_d->v())) {
      auto _value = Uint0::d11(Uint0::nil0());
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D10>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D10>(cur_d->v());
      auto _value = Uint0::d11(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D11>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D11>(cur_d->v());
      auto _value = Uint0::d12(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D12>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D12>(cur_d->v());
      auto _value = Uint0::d13(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D13>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D13>(cur_d->v());
      auto _value = Uint0::d14(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D14>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D14>(cur_d->v());
      auto _value = Uint0::d15(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D15>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D15>(cur_d->v());
      auto _value = Uint0::d16(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D16>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D16>(cur_d->v());
      auto _value = Uint0::d17(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D17>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D17>(cur_d->v());
      auto _value = Uint0::d18(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D18>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D18>(cur_d->v());
      auto _value = Uint0::d19(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::D19>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D19>(cur_d->v());
      auto _value = Uint0::da(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::Da>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Da>(cur_d->v());
      auto _value = Uint0::db(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::Db>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Db>(cur_d->v());
      auto _value = Uint0::dc(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::Dc>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Dc>(cur_d->v());
      auto _value = Uint0::dd(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::Dd>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Dd>(cur_d->v());
      auto _value = Uint0::de(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else if (std::holds_alternative<Uint0::De>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::De>(cur_d->v());
      auto _value = Uint0::df(crane::shared_child(d0));
      (_write ? *(*_write = std::make_shared<Uint0>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[d0] = std::get<Uint0::Df>(cur_d->v());
      auto _cell = Uint0::D10(nullptr);
      Uint0 &_node =
          _write ? *(*_write = std::make_shared<Uint0>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Uint0::D10>(_node.v_mut()).a0;
      cur_d = d0.get();
    }
  }
  return std::move(*_root);
}

uint64_t Nat::succ(uint64_t x) { return x + 1; }

uint64_t Nat::pred(uint64_t eta0_) {
  return crane::saturating_sub(eta0_, UINT64_C(1));
}

uint64_t Nat::add(uint64_t eta0_, uint64_t eta1_) { return eta0_ + eta1_; }

uint64_t Nat::double_(uint64_t eta0_) { return eta0_ + eta0_; }

uint64_t Nat::mul(uint64_t eta0_, uint64_t eta1_) { return eta0_ * eta1_; }

uint64_t Nat::sub(uint64_t eta0_, uint64_t eta1_) {
  return crane::saturating_sub(eta0_, eta1_);
}

bool Nat::eqb(uint64_t eta0_, uint64_t eta1_) { return eta0_ == eta1_; }

bool Nat::leb(uint64_t eta0_, uint64_t eta1_) { return eta0_ <= eta1_; }

bool Nat::ltb(uint64_t eta0_, uint64_t eta1_) { return eta0_ < eta1_; }

Comparison Nat::compare(uint64_t eta0_, uint64_t eta1_) {
  return eta0_ < eta1_ ? Comparison::LT
                       : (eta1_ < eta0_ ? Comparison::GT : Comparison::EQ);
}

uint64_t Nat::max(uint64_t eta0_, uint64_t eta1_) {
  return std::max(eta0_, eta1_);
}

uint64_t Nat::min(uint64_t eta0_, uint64_t eta1_) {
  return std::min(eta0_, eta1_);
}

bool Nat::even(uint64_t n) {
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return false;
    }
    uint64_t n_ = n0 - 1;
    n = n_;
  }
  return true;
}

bool Nat::odd(uint64_t n) { return !even(n); }

uint64_t Nat::pow(uint64_t n, uint64_t m) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t m;
  };

  struct _after_pow {};

  using _frame = std::variant<_call, _after_pow>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [m] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (m == 0) {
        _result = 1;
      } else {
        uint64_t m0 = m - 1;
        _stack.emplace_back(_after_pow{});
        _stack.emplace_back(_call{m0});
      }
    } else {
      _stack.pop_back();
      _result = n * _result;
    }
  }
  return _result;
}

uint64_t Nat::tail_add(uint64_t n, uint64_t m) {
  while (n != 0) {
    ++m;
    --n;
  }
  return m;
}

uint64_t Nat::tail_addmul(uint64_t r, uint64_t n, uint64_t m) {
  while (n != 0) {
    --n;
    r = tail_add(m, r);
  }
  return r;
}

uint64_t Nat::tail_mul(uint64_t n, uint64_t m) { return tail_addmul(0, n, m); }

uint64_t Nat::of_uint_acc(const Uint &d, uint64_t acc) {
  const Uint *cur_d = &d;
  while (true) {
    if (std::holds_alternative<Uint::Nil>(cur_d->v())) {
      return acc;
    } else if (std::holds_alternative<Uint::D0>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D0>(cur_d->v());
      acc = tail_mul(10, acc);
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D1>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D1>(cur_d->v());
      acc = tail_mul(10, acc) + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D2>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D2>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D3>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D3>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D4>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D4>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D5>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D5>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D6>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D6>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D7>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D7>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint::D8>(cur_d->v())) {
      const auto &[d0] = std::get<Uint::D8>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else {
      const auto &[d0] = std::get<Uint::D9>(cur_d->v());
      acc = tail_mul(10, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    }
  }
}

uint64_t Nat::of_uint(const Uint &d) { return of_uint_acc(d, 0); }

uint64_t Nat::of_hex_uint_acc(const Uint0 &d, uint64_t acc) {
  const Uint0 *cur_d = &d;
  while (true) {
    if (std::holds_alternative<Uint0::Nil0>(cur_d->v())) {
      return acc;
    } else if (std::holds_alternative<Uint0::D10>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D10>(cur_d->v());
      acc = tail_mul(16, acc);
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D11>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D11>(cur_d->v());
      acc = tail_mul(16, acc) + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D12>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D12>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D13>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D13>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D14>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D14>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D15>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D15>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D16>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D16>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D17>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D17>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D18>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D18>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::D19>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::D19>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::Da>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Da>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::Db>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Db>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::Dc>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Dc>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::Dd>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::Dd>(cur_d->v());
      acc =
          tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
      cur_d = d0.get();
    } else if (std::holds_alternative<Uint0::De>(cur_d->v())) {
      const auto &[d0] = std::get<Uint0::De>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
            1 + 1;
      cur_d = d0.get();
    } else {
      const auto &[d0] = std::get<Uint0::Df>(cur_d->v());
      acc = tail_mul(16, acc) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
            1 + 1 + 1;
      cur_d = d0.get();
    }
  }
}

uint64_t Nat::of_hex_uint(const Uint0 &d) { return of_hex_uint_acc(d, 0); }

uint64_t Nat::of_num_uint(const Uint1 &d) {
  if (std::holds_alternative<Uint1::UIntDecimal>(d.v())) {
    const auto &[d0] = std::get<Uint1::UIntDecimal>(d.v());
    return of_uint(d0);
  } else {
    const auto &[d0] = std::get<Uint1::UIntHexadecimal>(d.v());
    return of_hex_uint(d0);
  }
}

Uint Nat::to_little_uint(uint64_t n, Uint acc) {
  Uint cur_acc = std::move(acc);
  while (n != 0) {
    cur_acc = Little::succ(cur_acc);
    --n;
  }
  return cur_acc;
}

Uint Nat::to_uint(uint64_t n) {
  return to_little_uint(n, Uint::d0(Uint::nil())).rev();
}

Uint0 Nat::to_little_hex_uint(uint64_t n, Uint0 acc) {
  Uint0 cur_acc = std::move(acc);
  while (n != 0) {
    cur_acc = Coq_Little::succ(cur_acc);
    --n;
  }
  return cur_acc;
}

Uint0 Nat::to_hex_uint(uint64_t n) {
  return to_little_hex_uint(n, Uint0::d10(Uint0::nil0())).rev0();
}

Uint1 Nat::to_num_uint(uint64_t n) { return Uint1::uintdecimal(to_uint(n)); }

Uint1 Nat::to_num_hex_uint(uint64_t n) {
  return Uint1::uinthexadecimal(to_hex_uint(n));
}

std::optional<uint64_t> Nat::of_int(const Signed_int &d) {
  auto &&_sv = d.norm();
  if (std::holds_alternative<Signed_int::Neg>(_sv.v())) {
    return std::optional<uint64_t>();
  } else {
    const auto &[u] = std::get<Signed_int::Pos>(_sv.v());
    return std::make_optional<uint64_t>(of_uint(u));
  }
}

std::optional<uint64_t> Nat::of_hex_int(const Signed_int0 &d) {
  auto &&_sv = d.norm0();
  if (std::holds_alternative<Signed_int0::Neg0>(_sv.v())) {
    return std::optional<uint64_t>();
  } else {
    const auto &[u] = std::get<Signed_int0::Pos0>(_sv.v());
    return std::make_optional<uint64_t>(of_hex_uint(u));
  }
}

std::optional<uint64_t> Nat::of_num_int(const Signed_int1 &d) {
  if (std::holds_alternative<Signed_int1::IntDecimal>(d.v())) {
    const auto &[d0] = std::get<Signed_int1::IntDecimal>(d.v());
    return of_int(d0);
  } else {
    const auto &[d0] = std::get<Signed_int1::IntHexadecimal>(d.v());
    return of_hex_int(d0);
  }
}

Signed_int Nat::to_int(uint64_t n) { return Signed_int::pos(to_uint(n)); }

Signed_int0 Nat::to_hex_int(uint64_t n) {
  return Signed_int0::pos0(to_hex_uint(n));
}

Signed_int1 Nat::to_num_int(uint64_t n) {
  return Signed_int1::intdecimal(to_int(n));
}

std::pair<uint64_t, uint64_t> Nat::divmod(uint64_t x, uint64_t y, uint64_t q,
                                          uint64_t u) {
  while (x != 0) {
    uint64_t x_ = x - 1;
    if (u == 0) {
      u = y;
      ++q;
    } else {
      uint64_t u_ = u - 1;
      u = u_;
    }
    x = x_;
  }
  return std::make_pair(q, u);
}

uint64_t Nat::div(uint64_t eta0_, uint64_t eta1_) {
  return eta1_ != 0 ? eta0_ / eta1_ : 0;
}

uint64_t Nat::modulo(uint64_t eta0_, uint64_t eta1_) {
  return eta1_ != 0 ? eta0_ % eta1_ : eta0_;
}

uint64_t Nat::gcd(uint64_t a, uint64_t b) {
  while (a != 0) {
    uint64_t a_ = a - 1;
    uint64_t _next_b = a_ + 1;
    uint64_t S1 = a_ + 1;
    a = S1 != 0 ? b % S1 : b;
    b = _next_b;
  }
  return b;
}

uint64_t Nat::square(uint64_t n) { return n * n; }

uint64_t Nat::sqrt_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r) {
  while (k != 0) {
    uint64_t k_ = k - 1;
    if (r == 0) {
      uint64_t _next_q = q + 1 + 1;
      r = q + 1 + 1;
      ++p;
      k = k_;
      q = _next_q;
    } else {
      uint64_t r_ = r - 1;
      r = r_;
      k = k_;
    }
  }
  return p;
}

uint64_t Nat::sqrt(uint64_t n) { return sqrt_iter(n, 0, 0, 0); }

uint64_t Nat::log2_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r) {
  while (k != 0) {
    uint64_t k_ = k - 1;
    if (r == 0) {
      uint64_t _next_q = q + 1;
      r = q;
      ++p;
      k = k_;
      q = _next_q;
    } else {
      uint64_t r_ = r - 1;
      r = r_;
      ++q;
      k = k_;
    }
  }
  return p;
}

uint64_t Nat::log2(uint64_t n) {
  return log2_iter(crane::saturating_sub(n, UINT64_C(1)), 0, 1, 0);
}

uint64_t Nat::div2(uint64_t n) {
  std::size_t _pending = 0;
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    }
    uint64_t n_ = n0 - 1;
    ++_pending;
    n = n_;
  }
  uint64_t _result = 0;
  while (_pending != 0) {
    ++_result;
    --_pending;
  }
  return _result;
}

bool Nat::testbit(uint64_t a, uint64_t n) {
  while (n != 0) {
    --n;
    a = div2(a);
  }
  return odd(a);
}

uint64_t Nat::shiftl(uint64_t a, uint64_t n) {
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  uint64_t _result = a;
  while (_pending != 0) {
    _result = _result + _result;
    --_pending;
  }
  return _result;
}

uint64_t Nat::shiftr(uint64_t a, uint64_t n) {
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  uint64_t _result = a;
  while (_pending != 0) {
    _result = div2(_result);
    --_pending;
  }
  return _result;
}

uint64_t Nat::land(uint64_t a, uint64_t b) {
  return bitwise(
      [](bool _x0, bool _x1) -> bool { return _x0 && _x1; },
      a,
      a,
      b);
}

uint64_t Nat::lor(uint64_t a, uint64_t b) {
  return bitwise(
      [](bool _x0, bool _x1) -> bool { return _x0 || _x1; },
      std::max(a, b),
      a,
      b);
}

uint64_t Nat::ldiff(uint64_t a, uint64_t b) {
  return bitwise([](bool b0, bool b_) { return b0 && !b_; }, a, a, b);
}

uint64_t Nat::lxor(uint64_t a, uint64_t b) {
  return bitwise(Datatypes::xorb, std::max(a, b), a, b);
}

Decidable Nat::Decidable_eq_nat(uint64_t x, uint64_t y) {
  return Decidable{x == y};
}

Decidable Nat::Decidable_le_nat(uint64_t x, uint64_t y) {
  return Decidable{x <= y};
}

bool Nat::eq_dec(uint64_t eta0_, uint64_t eta1_) { return eta0_ == eta1_; }

Reflect Nat::leb_spec0(uint64_t x, uint64_t y) {
  return Bool::iff_reflect(x <= y);
}

Reflect Nat::ltb_spec0(uint64_t x, uint64_t y) {
  return Bool::iff_reflect(x < y);
}

bool Nat::Private_Dec::max_dec(uint64_t n, uint64_t m) {
  return max_case<bool>(
      n,
      m,
      [](uint64_t, uint64_t, bool h0) -> bool { return h0; },
      true,
      false);
}

bool Nat::Private_Dec::min_dec(uint64_t n, uint64_t m) {
  return min_case<bool>(
      n,
      m,
      [](uint64_t, uint64_t, bool h0) -> bool { return h0; },
      true,
      false);
}

bool Nat::max_dec(uint64_t n, uint64_t m) { return Private_Dec::max_dec(n, m); }

bool Nat::min_dec(uint64_t n, uint64_t m) { return Private_Dec::min_dec(n, m); }

uint64_t Nat::sqrt_up(uint64_t a) {
  switch ((0 < a ? Comparison::LT
                 : (a < 0 ? Comparison::GT : Comparison::EQ))) {
  case Comparison::LT: {
    return sqrt(crane::saturating_sub(a, UINT64_C(1))) + 1;
  }
  default: {
    return 0;
  }
  }
}

uint64_t Nat::log2_up(uint64_t a) {
  switch ((1 < a ? Comparison::LT
                 : (a < 1 ? Comparison::GT : Comparison::EQ))) {
  case Comparison::LT: {
    return log2(crane::saturating_sub(a, UINT64_C(1))) + 1;
  }
  default: {
    return 0;
  }
  }
}

uint64_t Nat::Private_NLcmProp::lcm(uint64_t a, uint64_t b) {
  auto gcd1 = gcd(a, b);
  return a * (gcd1 != 0 ? b / gcd1 : 0);
}

uint64_t Nat::lcm(uint64_t a, uint64_t b) {
  auto gcd1 = gcd(a, b);
  return a * (gcd1 != 0 ? b / gcd1 : 0);
}

Reflect Nat::eqb_spec(uint64_t x, uint64_t y) {
  return Bool::iff_reflect(x == y);
}

uint64_t Nat::b2n(bool b) {
  if (b) {
    return 1;
  }
  return 0;
}

uint64_t Nat::setbit(uint64_t a, uint64_t n) { return lor(a, shiftl(1, n)); }

uint64_t Nat::clearbit(uint64_t a, uint64_t n) {
  return ldiff(a, shiftl(1, n));
}

uint64_t Nat::ones(uint64_t n) {
  return crane::saturating_sub(shiftl(1, n), UINT64_C(1));
}

uint64_t Nat::lnot(uint64_t a, uint64_t n) { return lxor(a, ones(n)); }

bool Nat::Even_Odd_dec(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_Even_Odd_dec {};

  using _frame = std::variant<_call, _after_Even_Odd_dec>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = true;
      } else {
        uint64_t n0 = n - 1;
        _stack.emplace_back(_after_Even_Odd_dec{});
        _stack.emplace_back(_call{n0});
      }
    } else {
      _stack.pop_back();
      if (_result) {
        _result = false;
      } else {
        _result = true;
      }
    }
  }
  return _result;
}

Nat::EvenT Nat::EvenT_2(uint64_t, uint64_t h0) {
  // Precondition: n == (2 * m)
  const uint64_t &x = h0;
  return x + 1;
}

Nat::OddT Nat::OddT_2(uint64_t, uint64_t h0) {
  // Precondition: n == (2 * m + 1)
  const uint64_t &x = h0;
  return x + 1;
}

Nat::OddT Nat::EvenT_S_OddT(uint64_t, uint64_t h) {
  // Precondition: (S n) == (2 * m)
  const uint64_t &x = h;
  if (x == 0) {
    throw std::logic_error("absurd case");
  }
  uint64_t n = x - 1;
  return n;
}

Nat::EvenT Nat::OddT_S_EvenT(uint64_t, uint64_t h) {
  // Precondition: (S n) == (2 * m + 1)
  const uint64_t &x = h;
  return x;
}

Nat::EvenT Nat::even_EvenT(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_even_EvenT {
    uint64_t n1;
  };

  using _frame = std::variant<_call, _after_even_EvenT>;
  Nat::EvenT _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = EvenT_0;
      } else {
        uint64_t n0 = n - 1;
        if (n0 == 0) {
          throw std::logic_error("absurd case");
        } else {
          uint64_t n1 = n0 - 1;
          _stack.emplace_back(_after_even_EvenT{n1});
          _stack.emplace_back(_call{n1});
        }
      }
    } else {
      auto [n1] = std::move(std::get<_after_even_EvenT>(_popped));
      _stack.pop_back();
      uint64_t he = std::move(_result);
      _result = EvenT_2(n1, he);
    }
  }
  return _result;
}

Nat::OddT Nat::odd_OddT(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_odd_OddT {
    uint64_t n1;
  };

  using _frame = std::variant<_call, _after_odd_OddT>;
  Nat::OddT _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        throw std::logic_error("absurd case");
      }
      uint64_t n0 = n - 1;
      if (n0 == 0) {
        _result = OddT_1;
      } else {
        uint64_t n1 = n0 - 1;
        _stack.emplace_back(_after_odd_OddT{n1});
        _stack.emplace_back(_call{n1});
      }
    } else {
      auto [n1] = std::move(std::get<_after_odd_OddT>(_popped));
      _stack.pop_back();
      uint64_t he = std::move(_result);
      _result = OddT_2(n1, he);
    }
  }
  return _result;
}

Nat::EvenT Nat::Even_EvenT(uint64_t x) { return even_EvenT(x); }

Nat::OddT Nat::Odd_OddT(uint64_t x) { return odd_OddT(x); }

Sum<Nat::EvenT, Nat::OddT> Nat::EvenT_OddT_dec(uint64_t n) {
  return even(n) ? Sum<Nat::EvenT, Nat::OddT>::inl(even_EvenT(n))
                 : Sum<Nat::EvenT, Nat::OddT>::inr(odd_OddT(n));
}

void init_ST(std::span<node<uint64_t>> a, const List<uint64_t> &elems,
             uint64_t n, uint64_t i) {
  const List<uint64_t> *cur_elems = &elems;
  while (i < n) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_elems->v())) {
      [&]() -> std::monostate {
        throw std::runtime_error(std::string("init_ST: not enough elements"));
      }();
      return;
    }
    const auto &[el, rest] = std::get<List<uint64_t>::Cons>(cur_elems->v());
    a[i] = node<uint64_t>{i, 0, el};
    ++i;
    cur_elems = rest.get();
  }
}

std::shared_ptr<std::vector<node<T>>> make_ST(uint64_t n, uint64_t def,
                                              const List<uint64_t> &elems) {
  std::shared_ptr<std::vector<node<T>>> a =
      std::make_shared<std::vector<node<T>>>(n, node<uint64_t>{0, 0, def});
  init_ST(*a, elems, n, 0);
  return a;
}

uint64_t find_ST(std::span<node<uint64_t>> a, uint64_t fuel, uint64_t x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t x;
    uint64_t fuel;
  };

  struct _after_find_ST {
    uint64_t x;
    uint64_t k;
    uint64_t el;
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
        auto _cs = a[x];
        uint64_t p = std::move(_cs).parent;
        uint64_t k = std::move(_cs).rank;
        uint64_t el = std::move(_cs).data;
        if (p == x) {
          _result = x;
        } else {
          _stack.emplace_back(_after_find_ST{x, k, el});
          _stack.emplace_back(_call{p, fuel_});
        }
      }
    } else {
      auto [x, k, el] = std::move(std::get<_after_find_ST>(_popped));
      _stack.pop_back();
      a[x] = node<uint64_t>{_result, k, el};
    }
  }
  return _result;
}

void union_ST(uint64_t n, std::span<node<uint64_t>> a, uint64_t x, uint64_t y) {
  uint64_t rx = find_ST(a, n, x);
  uint64_t ry = find_ST(a, n, y);
  if (rx == ry) {
    return;
  }
  auto _cs = a[rx];
  uint64_t kx = std::move(_cs).rank;
  uint64_t ex = std::move(_cs).data;
  auto _cs1 = a[ry];
  uint64_t ky = std::move(_cs1).rank;
  uint64_t ey = std::move(_cs1).data;
  if (kx < ky) {
    a[rx] = node<uint64_t>{ry, kx, ex};
  } else if (ky < kx) {
    a[ry] = node<uint64_t>{rx, ky, ey};
  } else {
    a[ry] = node<uint64_t>{rx, ky, ey};
    a[rx] = node<uint64_t>{rx, kx + 1, ex};
  }
}

bool same_ST(uint64_t n, std::span<node<uint64_t>> a, uint64_t x, uint64_t y) {
  uint64_t rx = find_ST(a, n, x);
  uint64_t ry = find_ST(a, n, y);
  return rx == ry;
}

List<bool> run_ST(uint64_t n, std::span<node<uint64_t>> a,
                  const List<Op> &ops) {
  // _stack holds the calls still to run and the work left after each.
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
      const List<Op> &ops = *std::get<_call>(_popped).ops;
      _stack.pop_back();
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

List<bool> union_find_ST_fuel(uint64_t n, const List<Op> &ops) {
  List<uint64_t> elems = ListDef::seq(0, n);
  uint64_t def = 0;
  std::shared_ptr<std::vector<node<uint64_t>>> a = make_ST(n, def, elems);
  return run_ST(n, *a, ops);
}

uint64_t find_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                     uint64_t x) {
  return crane::rec<uint64_t, uint64_t>(
      [=, a = a](uint64_t x0) {
        node<uint64_t> u = (*a)[x0];
        if (u.parent == x0) {
          return x0;
        }
        uint64_t r = crane::rec_call<uint64_t, uint64_t>(u.parent);
        (*a)[x0] = node<uint64_t>{r, u.rank, u.data};
        return r;
      },
      x);
}

void union_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                  uint64_t x, uint64_t y) {
  uint64_t rx = find_ST_rec(a, x);
  uint64_t ry = find_ST_rec(a, y);
  if (rx == ry) {
    return;
  }
  auto _cs = (*a)[rx];
  uint64_t kx = std::move(_cs).rank;
  uint64_t ex = std::move(_cs).data;
  auto _cs1 = (*a)[ry];
  uint64_t ky = std::move(_cs1).rank;
  uint64_t ey = std::move(_cs1).data;
  if (kx < ky) {
    (*a)[rx] = node<uint64_t>{ry, kx, ex};
  } else if (ky < kx) {
    (*a)[ry] = node<uint64_t>{rx, ky, ey};
  } else {
    (*a)[ry] = node<uint64_t>{rx, ky, ey};
    (*a)[rx] = node<uint64_t>{rx, kx + 1, ex};
  }
}

bool same_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                 uint64_t x, uint64_t y) {
  uint64_t rx = find_ST_rec(a, x);
  uint64_t ry = find_ST_rec(a, y);
  return rx == ry;
}

List<bool> run_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                      const List<Op> &ops) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<Op> *ops;
  };

  struct _after_run_ST_rec {
    bool b;
  };

  using _frame = std::variant<_call, _after_run_ST_rec>;
  List<bool> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ops});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<Op> &ops = *std::get<_call>(_popped).ops;
      _stack.pop_back();
      if (std::holds_alternative<List<Op>::Nil>(ops.v())) {
        _result = List<bool>::nil();
      } else {
        const auto &[o, ops_] = std::get<List<Op>::Cons>(ops.v());
        if (std::holds_alternative<Op::Union>(o.v())) {
          const auto &[x, y] = std::get<Op::Union>(o.v());
          union_ST_rec(a, x, y);
          _stack.emplace_back(_call{ops_.get()});
        } else {
          const auto &[x, y] = std::get<Op::Same>(o.v());
          bool b = same_ST_rec(a, x, y);
          _stack.emplace_back(_after_run_ST_rec{b});
          _stack.emplace_back(_call{ops_.get()});
        }
      }
    } else {
      auto [b] = std::move(std::get<_after_run_ST_rec>(_popped));
      _stack.pop_back();
      List<bool> bs = std::move(_result);
      _result = List<bool>::cons(b, std::move(bs));
    }
  }
  return _result;
}

List<bool> union_find_ST_rec(uint64_t n, const List<Op> &ops) {
  List<uint64_t> elems = ListDef::seq(0, n);
  uint64_t def = 0;
  std::shared_ptr<std::vector<node<uint64_t>>> a = make_ST(n, def, elems);
  return run_ST_rec(a, ops);
}

L mk_set(uint64_t init) { return FunSet::add(init, FunSet::empty()); }

std::optional<L> find_fun(const FunForest::t_ &f, uint64_t el) {
  FunForest::t_ sets_with_el = FunForest::filter(
      [=](FunSet::t _x0) -> bool { return FunSet::mem(el, _x0); },
      f);
  return FunForest::max_elt(std::move(sets_with_el));
}

std::optional<Forest> union_fun(const FunForest::t_ &f, uint64_t x,
                                uint64_t y) {
  std::optional<FunSet::t_> x_opt = find_fun(f, x);
  std::optional<FunSet::t_> y_opt = find_fun(f, y);
  if (x_opt.has_value()) {
    const FunSet::t_ &x_l = *x_opt;
    if (y_opt.has_value()) {
      const FunSet::t_ &y_l = *y_opt;
      FunSet::t_ new_set = FunSet::union_(x_l, y_l);
      FunForest::t_ forest_sans_old =
          FunForest::remove(y_l, FunForest::remove(x_l, f));
      return std::make_optional<Forest>(
          FunForest::add(std::move(new_set), std::move(forest_sans_old)));
    }
    return std::optional<Forest>();
  }
  return std::optional<Forest>();
}

bool same_fun(const FunForest::t_ &f, uint64_t el1, uint64_t el2) {
  crane::fn<bool(FunSet::t_)> filter_fun = [=](const FunSet::t_ &f0) {
    return FunSet::mem(el1, f0) && FunSet::mem(el2, f0);
  };
  FunForest::t_ forest_with_both = FunForest::filter(std::move(filter_fun), f);
  return !FunForest::is_empty(std::move(forest_with_both));
}

Forest init_elems(uint64_t num_elems, FunForest::t_ elems) {
  FunForest::t_ cur_elems = std::move(elems);
  while (num_elems != 0) {
    --num_elems;
    cur_elems = FunForest::add(mk_set(num_elems), std::move(cur_elems));
  }
  return cur_elems;
}

std::optional<std::pair<List<bool>, Forest>>
run_fun(const List<Op> &ops, const List<bool> &test_list,
        const FunForest::t_ &f) {
  FunForest::t_ cur_f = f;
  List<bool> cur_test_list = test_list;
  const List<Op> *cur_ops = &ops;
  while (const auto *c = std::get_if<List<Op>::Cons>(&cur_ops->v())) {
    const auto &[o, ops_] = *c;
    if (std::holds_alternative<Op::Union>(o.v())) {
      const auto &[x, y] = std::get<Op::Union>(o.v());
      auto _cs = union_fun(cur_f, x, y);
      if (_cs.has_value()) {
        const FunForest::t_ &f_ = *_cs;
        cur_f = f_;
        cur_ops = ops_.get();
      } else {
        return std::optional<std::pair<List<bool>, Forest>>();
      }
    } else {
      const auto &[x, y] = std::get<Op::Same>(o.v());
      bool same_result = same_fun(cur_f, x, y);
      cur_test_list = List<bool>::cons(same_result, std::move(cur_test_list));
      cur_ops = ops_.get();
    }
  }
  return std::make_optional<std::pair<List<bool>, Forest>>(
      std::make_pair(cur_test_list.rev1(), cur_f));
}

List<bool> UnionFind::union_find_ST_fuel(uint64_t n, const List<Op> &ops) {
  return ::union_find_ST_fuel(n, ops);
}

List<bool> UnionFind::union_find_ST_rec(uint64_t n, const List<Op> &ops) {
  return ::union_find_ST_rec(n, ops);
}

List<bool> UnionFind::union_find_fun(uint64_t num_elems, const List<Op> &ops) {
  auto _cs = run_fun(ops, List<bool>::nil(),
                     init_elems(num_elems, FunForest::empty()));
  if (_cs.has_value()) {
    const std::pair<List<bool>, FunForest::t_> &p = *_cs;
    const auto &[test_list, _] = p;
    return test_list;
  } else {
    return List<bool>::nil();
  }
}

bool Datatypes::xorb(bool b1, bool b2) {
  if (b1) {
    return !b2;
  }
  return b2;
}

CompareSpecT Datatypes::CompareSpec2Type(Comparison c) {
  switch (c) {
  case Comparison::EQ: {
    return CompareSpecT::COMPEQT;
  }
  case Comparison::LT: {
    return CompareSpecT::COMPLTT;
  }
  case Comparison::GT: {
    return CompareSpecT::COMPGTT;
  }
  default:
    std::unreachable();
  }
}

Reflect Bool::iff_reflect(bool b) {
  if (b) {
    return Reflect::REFLECTT;
  }
  return Reflect::REFLECTF;
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (len != 0) {
    auto _cell = List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --len;
    ++start;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
