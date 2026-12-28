#include "Hexadecimal.h"

#include "Decimal.h"

namespace Hexadecimal {
Uint::~Uint() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  auto _next = [&](variant_t &_v) -> std::shared_ptr<Uint> {
    if (auto *_alt = std::get_if<D0>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D1>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D2>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D3>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D4>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D5>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D6>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D7>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D8>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<D9>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<Da>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<Db>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<Dc>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<Dd>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<De>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    if (auto *_alt = std::get_if<Df>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    return nullptr;
  };
  std::shared_ptr<Uint> _cur = _next(v_mut());
  while (_cur) {
    _cur = _next(_cur->v_mut());
  }
}

bool Uint::uint_beq(const Uint &y) const {
  const Uint *cur = this;
  const Uint *cur_y = &y;
  while (true) {
    if (std::holds_alternative<Uint::Nil>(cur->v())) {
      if (std::holds_alternative<Uint::Nil>(cur_y->v())) {
        return true;
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D0>(cur->v())) {
      const auto &[x0] = std::get<Uint::D0>(cur->v());
      if (std::holds_alternative<Uint::D0>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D0>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D1>(cur->v())) {
      const auto &[x0] = std::get<Uint::D1>(cur->v());
      if (std::holds_alternative<Uint::D1>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D1>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D2>(cur->v())) {
      const auto &[x0] = std::get<Uint::D2>(cur->v());
      if (std::holds_alternative<Uint::D2>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D2>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D3>(cur->v())) {
      const auto &[x0] = std::get<Uint::D3>(cur->v());
      if (std::holds_alternative<Uint::D3>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D3>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D4>(cur->v())) {
      const auto &[x0] = std::get<Uint::D4>(cur->v());
      if (std::holds_alternative<Uint::D4>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D4>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D5>(cur->v())) {
      const auto &[x0] = std::get<Uint::D5>(cur->v());
      if (std::holds_alternative<Uint::D5>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D5>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D6>(cur->v())) {
      const auto &[x0] = std::get<Uint::D6>(cur->v());
      if (std::holds_alternative<Uint::D6>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D6>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D7>(cur->v())) {
      const auto &[x0] = std::get<Uint::D7>(cur->v());
      if (std::holds_alternative<Uint::D7>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D7>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D8>(cur->v())) {
      const auto &[x0] = std::get<Uint::D8>(cur->v());
      if (std::holds_alternative<Uint::D8>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D8>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::D9>(cur->v())) {
      const auto &[x0] = std::get<Uint::D9>(cur->v());
      if (std::holds_alternative<Uint::D9>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::D9>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::Da>(cur->v())) {
      const auto &[x0] = std::get<Uint::Da>(cur->v());
      if (std::holds_alternative<Uint::Da>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::Da>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::Db>(cur->v())) {
      const auto &[x0] = std::get<Uint::Db>(cur->v());
      if (std::holds_alternative<Uint::Db>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::Db>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::Dc>(cur->v())) {
      const auto &[x0] = std::get<Uint::Dc>(cur->v());
      if (std::holds_alternative<Uint::Dc>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::Dc>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::Dd>(cur->v())) {
      const auto &[x0] = std::get<Uint::Dd>(cur->v());
      if (std::holds_alternative<Uint::Dd>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::Dd>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else if (std::holds_alternative<Uint::De>(cur->v())) {
      const auto &[x0] = std::get<Uint::De>(cur->v());
      if (std::holds_alternative<Uint::De>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::De>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    } else {
      const auto &[x0] = std::get<Uint::Df>(cur->v());
      if (std::holds_alternative<Uint::Df>(cur_y->v())) {
        const auto &[x1] = std::get<Uint::Df>(cur_y->v());
        cur = x0.get();
        cur_y = x1.get();
      } else {
        return false;
      }
    }
  }
}

bool Uint::uint_eq_dec(const Uint &y) const {
  bool h;
  bool b = this->uint_beq(y);
  if (b) {
    h = true;
  } else {
    h = false;
  }
  return h;
}

uint64_t Uint::nb_digits() const {
  std::size_t _pending = 0;
  const Uint *cur = this;
  while (true) {
    if (std::holds_alternative<Uint::Nil>(cur->v())) {
      return _pending;
    } else if (std::holds_alternative<Uint::D0>(cur->v())) {
      const auto &[d0] = std::get<Uint::D0>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D1>(cur->v())) {
      const auto &[d0] = std::get<Uint::D1>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D2>(cur->v())) {
      const auto &[d0] = std::get<Uint::D2>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D3>(cur->v())) {
      const auto &[d0] = std::get<Uint::D3>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D4>(cur->v())) {
      const auto &[d0] = std::get<Uint::D4>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D5>(cur->v())) {
      const auto &[d0] = std::get<Uint::D5>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D6>(cur->v())) {
      const auto &[d0] = std::get<Uint::D6>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D7>(cur->v())) {
      const auto &[d0] = std::get<Uint::D7>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D8>(cur->v())) {
      const auto &[d0] = std::get<Uint::D8>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::D9>(cur->v())) {
      const auto &[d0] = std::get<Uint::D9>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::Da>(cur->v())) {
      const auto &[d0] = std::get<Uint::Da>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::Db>(cur->v())) {
      const auto &[d0] = std::get<Uint::Db>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::Dc>(cur->v())) {
      const auto &[d0] = std::get<Uint::Dc>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::Dd>(cur->v())) {
      const auto &[d0] = std::get<Uint::Dd>(cur->v());
      ++_pending;
      cur = d0.get();
    } else if (std::holds_alternative<Uint::De>(cur->v())) {
      const auto &[d0] = std::get<Uint::De>(cur->v());
      ++_pending;
      cur = d0.get();
    } else {
      const auto &[d0] = std::get<Uint::Df>(cur->v());
      ++_pending;
      cur = d0.get();
    }
  }
}

Uint Uint::nzhead() const {
  const Uint *cur = this;
  while (true) {
    if (std::holds_alternative<Uint::D0>(cur->v())) {
      const auto &[d0] = std::get<Uint::D0>(cur->v());
      cur = d0.get();
    } else {
      return *cur;
    }
  }
}

Uint Uint::unorm() const {
  auto &&_sv = this->nzhead();
  if (std::holds_alternative<Uint::Nil>(_sv.v())) {
    return Uint::d0(Uint::nil());
  } else if (std::holds_alternative<Uint::D0>(_sv.v())) {
    const auto &[u] = std::get<Uint::D0>(_sv.v());
    return Uint::d0(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D1>(_sv.v())) {
    const auto &[u] = std::get<Uint::D1>(_sv.v());
    return Uint::d1(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D2>(_sv.v())) {
    const auto &[u] = std::get<Uint::D2>(_sv.v());
    return Uint::d2(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D3>(_sv.v())) {
    const auto &[u] = std::get<Uint::D3>(_sv.v());
    return Uint::d3(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D4>(_sv.v())) {
    const auto &[u] = std::get<Uint::D4>(_sv.v());
    return Uint::d4(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D5>(_sv.v())) {
    const auto &[u] = std::get<Uint::D5>(_sv.v());
    return Uint::d5(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D6>(_sv.v())) {
    const auto &[u] = std::get<Uint::D6>(_sv.v());
    return Uint::d6(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D7>(_sv.v())) {
    const auto &[u] = std::get<Uint::D7>(_sv.v());
    return Uint::d7(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D8>(_sv.v())) {
    const auto &[u] = std::get<Uint::D8>(_sv.v());
    return Uint::d8(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::D9>(_sv.v())) {
    const auto &[u] = std::get<Uint::D9>(_sv.v());
    return Uint::d9(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::Da>(_sv.v())) {
    const auto &[u] = std::get<Uint::Da>(_sv.v());
    return Uint::da(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::Db>(_sv.v())) {
    const auto &[u] = std::get<Uint::Db>(_sv.v());
    return Uint::db(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::Dc>(_sv.v())) {
    const auto &[u] = std::get<Uint::Dc>(_sv.v());
    return Uint::dc(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::Dd>(_sv.v())) {
    const auto &[u] = std::get<Uint::Dd>(_sv.v());
    return Uint::dd(crane::shared_child(u));
  } else if (std::holds_alternative<Uint::De>(_sv.v())) {
    const auto &[u] = std::get<Uint::De>(_sv.v());
    return Uint::de(crane::shared_child(u));
  } else {
    const auto &[u] = std::get<Uint::Df>(_sv.v());
    return Uint::df(crane::shared_child(u));
  }
}

Uint Uint::revapp(Uint d_) const {
  const Uint *cur = this;
  Uint cur_d_ = std::move(d_);
  while (true) {
    if (std::holds_alternative<Uint::Nil>(cur->v())) {
      return cur_d_;
    } else if (std::holds_alternative<Uint::D0>(cur->v())) {
      const auto &[d0] = std::get<Uint::D0>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d0(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D1>(cur->v())) {
      const auto &[d0] = std::get<Uint::D1>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d1(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D2>(cur->v())) {
      const auto &[d0] = std::get<Uint::D2>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d2(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D3>(cur->v())) {
      const auto &[d0] = std::get<Uint::D3>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d3(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D4>(cur->v())) {
      const auto &[d0] = std::get<Uint::D4>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d4(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D5>(cur->v())) {
      const auto &[d0] = std::get<Uint::D5>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d5(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D6>(cur->v())) {
      const auto &[d0] = std::get<Uint::D6>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d6(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D7>(cur->v())) {
      const auto &[d0] = std::get<Uint::D7>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d7(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D8>(cur->v())) {
      const auto &[d0] = std::get<Uint::D8>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d8(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::D9>(cur->v())) {
      const auto &[d0] = std::get<Uint::D9>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::d9(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::Da>(cur->v())) {
      const auto &[d0] = std::get<Uint::Da>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::da(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::Db>(cur->v())) {
      const auto &[d0] = std::get<Uint::Db>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::db(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::Dc>(cur->v())) {
      const auto &[d0] = std::get<Uint::Dc>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::dc(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::Dd>(cur->v())) {
      const auto &[d0] = std::get<Uint::Dd>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::dd(std::move(cur_d_));
    } else if (std::holds_alternative<Uint::De>(cur->v())) {
      const auto &[d0] = std::get<Uint::De>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::de(std::move(cur_d_));
    } else {
      const auto &[d0] = std::get<Uint::Df>(cur->v());
      cur = d0.get();
      cur_d_ = Uint::df(std::move(cur_d_));
    }
  }
}

std::pair<Uint, uint64_t> Uint::nztail() const {
  auto aux = [&](const Uint &d_rev) -> std::pair<Uint, uint64_t> {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const Uint *d_rev;
    };

    struct _after_aux {};

    using _frame = std::variant<_call, _after_aux>;
    std::pair<Uint, uint64_t> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&d_rev});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const Uint &d_rev = *std::get<_call>(_popped).d_rev;
        _stack.pop_back();
        if (std::holds_alternative<Uint::D0>(d_rev.v())) {
          const auto &[d_rev0] = std::get<Uint::D0>(d_rev.v());
          _stack.emplace_back(_after_aux{});
          _stack.emplace_back(_call{d_rev0.get()});
        } else {
          _result = std::make_pair(d_rev, UINT64_C(0));
        }
      } else {
        _stack.pop_back();
        auto [r, n] = std::move(_result);
        _result = std::make_pair(std::move(r), n + 1);
      }
    }
    return _result;
  };
  auto [r, n] = aux(this->rev());
  return std::make_pair(r.rev(), n);
}

Uint Uint::del_head(uint64_t n) const {
  const Uint *cur = this;
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (std::holds_alternative<Uint::Nil>(cur->v())) {
      return Uint::d0(Uint::nil());
    } else if (std::holds_alternative<Uint::D0>(cur->v())) {
      const auto &[d0] = std::get<Uint::D0>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D1>(cur->v())) {
      const auto &[d0] = std::get<Uint::D1>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D2>(cur->v())) {
      const auto &[d0] = std::get<Uint::D2>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D3>(cur->v())) {
      const auto &[d0] = std::get<Uint::D3>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D4>(cur->v())) {
      const auto &[d0] = std::get<Uint::D4>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D5>(cur->v())) {
      const auto &[d0] = std::get<Uint::D5>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D6>(cur->v())) {
      const auto &[d0] = std::get<Uint::D6>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D7>(cur->v())) {
      const auto &[d0] = std::get<Uint::D7>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D8>(cur->v())) {
      const auto &[d0] = std::get<Uint::D8>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::D9>(cur->v())) {
      const auto &[d0] = std::get<Uint::D9>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::Da>(cur->v())) {
      const auto &[d0] = std::get<Uint::Da>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::Db>(cur->v())) {
      const auto &[d0] = std::get<Uint::Db>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::Dc>(cur->v())) {
      const auto &[d0] = std::get<Uint::Dc>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::Dd>(cur->v())) {
      const auto &[d0] = std::get<Uint::Dd>(cur->v());
      cur = d0.get();
      n = n0;
    } else if (std::holds_alternative<Uint::De>(cur->v())) {
      const auto &[d0] = std::get<Uint::De>(cur->v());
      cur = d0.get();
      n = n0;
    } else {
      const auto &[d0] = std::get<Uint::Df>(cur->v());
      cur = d0.get();
      n = n0;
    }
  }
  return *cur;
}

bool Signed_int::signed_int_beq(const Signed_int &y) const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d] = std::get<Signed_int::Pos>(this->v());
    if (std::holds_alternative<Signed_int::Neg>(y.v())) {
      return false;
    } else {
      const auto &[d0] = std::get<Signed_int::Pos>(y.v());
      return d.uint_beq(d0);
    }
  } else {
    const auto &[d] = std::get<Signed_int::Neg>(this->v());
    if (std::holds_alternative<Signed_int::Pos>(y.v())) {
      return false;
    } else {
      const auto &[d0] = std::get<Signed_int::Neg>(y.v());
      return d.uint_beq(d0);
    }
  }
}

bool Signed_int::signed_int_eq_dec(const Signed_int &y) const {
  bool h;
  bool b = this->signed_int_beq(y);
  if (b) {
    h = true;
  } else {
    h = false;
  }
  return h;
}

Signed_int Signed_int::norm() const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d0] = std::get<Signed_int::Pos>(this->v());
    return Signed_int::pos(d0.unorm());
  } else {
    const auto &[d0] = std::get<Signed_int::Neg>(this->v());
    auto &&_sv0 = d0.nzhead();
    if (std::holds_alternative<Uint::Nil>(_sv0.v())) {
      return Signed_int::pos(Uint::d0(Uint::nil()));
    } else if (std::holds_alternative<Uint::D0>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D0>(_sv0.v());
      return Signed_int::neg(Uint::d0(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D1>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D1>(_sv0.v());
      return Signed_int::neg(Uint::d1(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D2>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D2>(_sv0.v());
      return Signed_int::neg(Uint::d2(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D3>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D3>(_sv0.v());
      return Signed_int::neg(Uint::d3(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D4>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D4>(_sv0.v());
      return Signed_int::neg(Uint::d4(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D5>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D5>(_sv0.v());
      return Signed_int::neg(Uint::d5(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D6>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D6>(_sv0.v());
      return Signed_int::neg(Uint::d6(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D7>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D7>(_sv0.v());
      return Signed_int::neg(Uint::d7(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D8>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D8>(_sv0.v());
      return Signed_int::neg(Uint::d8(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::D9>(_sv0.v())) {
      const auto &[u] = std::get<Uint::D9>(_sv0.v());
      return Signed_int::neg(Uint::d9(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::Da>(_sv0.v())) {
      const auto &[u] = std::get<Uint::Da>(_sv0.v());
      return Signed_int::neg(Uint::da(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::Db>(_sv0.v())) {
      const auto &[u] = std::get<Uint::Db>(_sv0.v());
      return Signed_int::neg(Uint::db(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::Dc>(_sv0.v())) {
      const auto &[u] = std::get<Uint::Dc>(_sv0.v());
      return Signed_int::neg(Uint::dc(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::Dd>(_sv0.v())) {
      const auto &[u] = std::get<Uint::Dd>(_sv0.v());
      return Signed_int::neg(Uint::dd(crane::shared_child(u)));
    } else if (std::holds_alternative<Uint::De>(_sv0.v())) {
      const auto &[u] = std::get<Uint::De>(_sv0.v());
      return Signed_int::neg(Uint::de(crane::shared_child(u)));
    } else {
      const auto &[u] = std::get<Uint::Df>(_sv0.v());
      return Signed_int::neg(Uint::df(crane::shared_child(u)));
    }
  }
}

Signed_int Signed_int::opp() const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d0] = std::get<Signed_int::Pos>(this->v());
    return Signed_int::neg(d0);
  } else {
    const auto &[d0] = std::get<Signed_int::Neg>(this->v());
    return Signed_int::pos(d0);
  }
}

Uint Signed_int::abs() const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d0] = std::get<Signed_int::Pos>(this->v());
    return d0;
  } else {
    const auto &[d0] = std::get<Signed_int::Neg>(this->v());
    return d0;
  }
}

Signed_int Signed_int::app_int(Uint d2) const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d3] = std::get<Signed_int::Pos>(this->v());
    return Signed_int::pos(d3.app(std::move(d2)));
  } else {
    const auto &[d3] = std::get<Signed_int::Neg>(this->v());
    return Signed_int::neg(d3.app(std::move(d2)));
  }
}

std::pair<Signed_int, uint64_t> Signed_int::nztail_int() const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d0] = std::get<Signed_int::Pos>(this->v());
    auto [r, n] = d0.nztail();
    return std::make_pair(Signed_int::pos(std::move(r)), n);
  } else {
    const auto &[d0] = std::get<Signed_int::Neg>(this->v());
    auto [r, n] = d0.nztail();
    return std::make_pair(Signed_int::neg(std::move(r)), n);
  }
}

Uint Signed_int::del_head_int(uint64_t n) const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d0] = std::get<Signed_int::Pos>(this->v());
    return d0.del_head(n);
  } else {
    const auto &[d0] = std::get<Signed_int::Neg>(this->v());
    return d0.del_head(n);
  }
}

Signed_int Signed_int::del_tail_int(uint64_t n) const {
  if (std::holds_alternative<Signed_int::Pos>(this->v())) {
    const auto &[d0] = std::get<Signed_int::Pos>(this->v());
    return Signed_int::pos(d0.del_tail(n));
  } else {
    const auto &[d0] = std::get<Signed_int::Neg>(this->v());
    return Signed_int::neg(d0.del_tail(n));
  }
}

bool Hexadecimal::hexadecimal_beq(const Hexadecimal &y) const {
  if (std::holds_alternative<Hexadecimal::Hexadecimal0>(this->v())) {
    const auto &[i, f] = std::get<Hexadecimal::Hexadecimal0>(this->v());
    if (std::holds_alternative<Hexadecimal::HexadecimalExp>(y.v())) {
      return false;
    } else {
      const auto &[i0, f0] = std::get<Hexadecimal::Hexadecimal0>(y.v());
      return i.signed_int_beq(i0) && f.uint_beq(f0);
    }
  } else {
    const auto &[i, f, e] = std::get<Hexadecimal::HexadecimalExp>(this->v());
    if (std::holds_alternative<Hexadecimal::Hexadecimal0>(y.v())) {
      return false;
    } else {
      const auto &[i0, f0, e0] = std::get<Hexadecimal::HexadecimalExp>(y.v());
      return i.signed_int_beq(i0) && f.uint_beq(f0) && e.signed_int_beq(e0);
    }
  }
}

bool Hexadecimal::hexadecimal_eq_dec(const Hexadecimal &y) const {
  bool h;
  bool b = this->hexadecimal_beq(y);
  if (b) {
    h = true;
  } else {
    h = false;
  }
  return h;
}

Uint Little::succ(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::d1(Uint::nil());
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d1(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d2(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d3(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d4(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d5(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::d6(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::d7(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::d8(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d9(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D9>(d.v())) {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::da(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Da>(d.v())) {
    const auto &[d0] = std::get<Uint::Da>(d.v());
    return Uint::db(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Db>(d.v())) {
    const auto &[d0] = std::get<Uint::Db>(d.v());
    return Uint::dc(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint::Dc>(d.v());
    return Uint::dd(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint::Dd>(d.v());
    return Uint::de(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::De>(d.v())) {
    const auto &[d0] = std::get<Uint::De>(d.v());
    return Uint::df(crane::shared_child(d0));
  } else {
    const auto &[d0] = std::get<Uint::Df>(d.v());
    return Uint::d0(succ(*d0));
  }
}

Uint Little::double_(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::nil();
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d0(double_(*d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d2(double_(*d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d4(double_(*d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d6(double_(*d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d8(double_(*d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::da(double_(*d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::dc(double_(*d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::de(double_(*d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d0(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D9>(d.v())) {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::d2(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Da>(d.v())) {
    const auto &[d0] = std::get<Uint::Da>(d.v());
    return Uint::d4(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Db>(d.v())) {
    const auto &[d0] = std::get<Uint::Db>(d.v());
    return Uint::d6(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint::Dc>(d.v());
    return Uint::d8(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint::Dd>(d.v());
    return Uint::da(succ_double(*d0));
  } else if (std::holds_alternative<Uint::De>(d.v())) {
    const auto &[d0] = std::get<Uint::De>(d.v());
    return Uint::dc(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint::Df>(d.v());
    return Uint::de(succ_double(*d0));
  }
}

Uint Little::succ_double(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::d1(Uint::nil());
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d1(double_(*d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d3(double_(*d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d5(double_(*d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d7(double_(*d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d9(double_(*d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::db(double_(*d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::dd(double_(*d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::df(double_(*d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d1(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D9>(d.v())) {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::d3(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Da>(d.v())) {
    const auto &[d0] = std::get<Uint::Da>(d.v());
    return Uint::d5(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Db>(d.v())) {
    const auto &[d0] = std::get<Uint::Db>(d.v());
    return Uint::d7(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint::Dc>(d.v());
    return Uint::d9(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint::Dd>(d.v());
    return Uint::db(succ_double(*d0));
  } else if (std::holds_alternative<Uint::De>(d.v())) {
    const auto &[d0] = std::get<Uint::De>(d.v());
    return Uint::dd(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint::Df>(d.v());
    return Uint::df(succ_double(*d0));
  }
}
} // namespace Hexadecimal
