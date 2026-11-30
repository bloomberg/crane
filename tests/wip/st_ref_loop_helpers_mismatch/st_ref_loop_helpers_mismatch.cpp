#include "st_ref_loop_helpers_mismatch.h"

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<typename Z::Zpos>(z.v())) {
    const auto &[a0] = std::get<typename Z::Zpos>(z.v());
    return Pos::to_nat(a0);
  } else {
    return 0;
  }
}

Z BinInt::abs(const Z &z) {
  if (std::holds_alternative<typename Z::Z0>(z.v())) {
    return Z::z0();
  } else if (std::holds_alternative<typename Z::Zpos>(z.v())) {
    const auto &[a0] = std::get<typename Z::Zpos>(z.v());
    return Z::zpos(a0);
  } else {
    const auto &[a0] = std::get<typename Z::Zneg>(z.v());
    return Z::zpos(a0);
  }
}

STRefLoopHelpersMismatch::stream STRefLoopHelpersMismatch::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename STRefLoopHelpersMismatch::stream::SCons {
        return {n, sconst(n)};
      });
}

STRefLoopHelpersMismatch::stream STRefLoopHelpersMismatch::sfrom(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename STRefLoopHelpersMismatch::stream::SCons {
        return {n, sfrom((n + 1))};
      });
}

STRefLoopHelpersMismatch::stream
STRefLoopHelpersMismatch::smap(const crane::fn<uint64_t(uint64_t)> &f,
                               const STRefLoopHelpersMismatch::stream &s) {
  const auto &[a0, a1] =
      std::get<typename STRefLoopHelpersMismatch::stream::SCons>(s.v());
  return stream::lazy_(
      [=,
       f = f]() mutable -> typename STRefLoopHelpersMismatch::stream::SCons {
        return {f(a0), smap(f, a1)};
      });
}

List<uint64_t>
STRefLoopHelpersMismatch::stake(uint64_t k,
                                const STRefLoopHelpersMismatch::stream &s) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  STRefLoopHelpersMismatch::stream _loop_s = s;
  while (true) {
    if (k <= 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t k_ = k - 1;
    const auto &[a0, a1] =
        std::get<typename STRefLoopHelpersMismatch::stream::SCons>(_loop_s.v());
    auto _cell = typename List<uint64_t>::Cons(a0, nullptr);
    List<uint64_t> &_node = (
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell)));
    _write = &std::get<typename List<uint64_t>::Cons>(_node.v_mut()).l;
    _loop_s = a1;
    k = k_;
    continue;
  }
  return std::move(*_root);
}

uint64_t
STRefLoopHelpersMismatch::shd(const STRefLoopHelpersMismatch::stream &s) {
  const auto &[a0, _] =
      std::get<typename STRefLoopHelpersMismatch::stream::SCons>(s.v());
  return a0;
}

STRefLoopHelpersMismatch::st<std::monostate>
STRefLoopHelpersMismatch::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

STRefLoopHelpersMismatch::stream
STRefLoopHelpersMismatch::stl(const STRefLoopHelpersMismatch::stream &s) {
  const auto &[_, a1] =
      std::get<typename STRefLoopHelpersMismatch::stream::SCons>(s.v());
  return a1;
}

uint64_t
STRefLoopHelpersMismatch::mt_obs(const STRefLoopHelpersMismatch::mterm &t) {
  // Explicit stack replaces the non-tail recursion of mt_obs: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    const STRefLoopHelpersMismatch::mterm *t;
  };

  struct _call_ml_obs_entry {
    const STRefLoopHelpersMismatch::mlist *l;
  };

  struct _after_ml_obs_entry_in_MAdd {
    uint64_t _tmp4;
  };

  struct _after_ml_obs_entry_in_MCons {
    uint64_t _tmp2;
  };

  struct _after_mt_obs_in_MAdd {
    const STRefLoopHelpersMismatch::mlist *a10;
  };

  struct _after_mt_obs_in_MCons {
    const STRefLoopHelpersMismatch::mlist *a1;
  };

  using _frame =
      std::variant<_call, _call_ml_obs_entry, _after_ml_obs_entry_in_MAdd,
                   _after_ml_obs_entry_in_MCons, _after_mt_obs_in_MAdd,
                   _after_mt_obs_in_MCons>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mterm &t = *_f.t;
      if (std::holds_alternative<typename STRefLoopHelpersMismatch::mterm::MLit>(
              t.v())) {
        const auto &[a00] =
            std::get<typename STRefLoopHelpersMismatch::mterm::MLit>(t.v());
        _result = std::move(a00);
      } else {
        const auto &[a00, a10] =
            std::get<typename STRefLoopHelpersMismatch::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_mt_obs_in_MAdd{crane_raw(a10)});
        _stack.emplace_back(_call{crane_raw(a00)});
      }
    } else if (std::holds_alternative<_call_ml_obs_entry>(_popped)) {
      auto _f = std::move(std::get<_call_ml_obs_entry>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mlist &l = *_f.l;
      if (std::holds_alternative<typename STRefLoopHelpersMismatch::mlist::MNil>(
              l.v())) {
        _result = 1;
      } else {
        const auto &[a0, a1] =
            std::get<typename STRefLoopHelpersMismatch::mlist::MCons>(l.v());
        _stack.emplace_back(_after_mt_obs_in_MCons{crane_raw(a1)});
        _stack.emplace_back(_call{crane_raw(a0)});
      }
    } else if (std::holds_alternative<_after_ml_obs_entry_in_MAdd>(_popped)) {
      auto _f = std::move(std::get<_after_ml_obs_entry_in_MAdd>(_popped));
      _stack.pop_back();
      auto _once1 = _f._tmp4 * UINT64_C(5) + _result;
      _result = _once1 % UINT64_C(10007);
    } else if (std::holds_alternative<_after_ml_obs_entry_in_MCons>(_popped)) {
      auto _f = std::move(std::get<_after_ml_obs_entry_in_MCons>(_popped));
      _stack.pop_back();
      auto _once2 = _f._tmp2 * UINT64_C(3) + _result;
      _result = _once2 % UINT64_C(10007);
    } else if (std::holds_alternative<_after_mt_obs_in_MAdd>(_popped)) {
      auto _f = std::move(std::get<_after_mt_obs_in_MAdd>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mlist &a10 = *_f.a10;
      _stack.emplace_back(_after_ml_obs_entry_in_MAdd{_result});
      _stack.emplace_back(_call_ml_obs_entry{&a10});
    } else {
      auto _f = std::move(std::get<_after_mt_obs_in_MCons>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mlist &a1 = *_f.a1;
      _stack.emplace_back(_after_ml_obs_entry_in_MCons{_result});
      _stack.emplace_back(_call_ml_obs_entry{&a1});
    }
  }
  return _result;
}

uint64_t
STRefLoopHelpersMismatch::ml_obs(const STRefLoopHelpersMismatch::mlist &l) {
  // Explicit stack replaces the non-tail recursion of ml_obs: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    const STRefLoopHelpersMismatch::mlist *l;
  };

  struct _call_mt_obs_entry {
    const STRefLoopHelpersMismatch::mterm *t;
  };

  struct _after_ml_obs_in_MAdd {
    uint64_t _tmp2;
  };

  struct _after_ml_obs_in_MCons {
    uint64_t _tmp4;
  };

  struct _after_mt_obs_entry_in_MAdd {
    const STRefLoopHelpersMismatch::mlist *a1;
  };

  struct _after_mt_obs_entry_in_MCons {
    const STRefLoopHelpersMismatch::mlist *a10;
  };

  using _frame = std::variant<
      _call, _call_mt_obs_entry, _after_ml_obs_in_MAdd, _after_ml_obs_in_MCons,
      _after_mt_obs_entry_in_MAdd, _after_mt_obs_entry_in_MCons>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mlist &l = *_f.l;
      if (std::holds_alternative<typename STRefLoopHelpersMismatch::mlist::MNil>(
              l.v())) {
        _result = 1;
      } else {
        const auto &[a00, a10] =
            std::get<typename STRefLoopHelpersMismatch::mlist::MCons>(l.v());
        _stack.emplace_back(_after_mt_obs_entry_in_MCons{crane_raw(a10)});
        _stack.emplace_back(_call_mt_obs_entry{crane_raw(a00)});
      }
    } else if (std::holds_alternative<_call_mt_obs_entry>(_popped)) {
      auto _f = std::move(std::get<_call_mt_obs_entry>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mterm &t = *_f.t;
      if (std::holds_alternative<typename STRefLoopHelpersMismatch::mterm::MLit>(
              t.v())) {
        const auto &[a0] =
            std::get<typename STRefLoopHelpersMismatch::mterm::MLit>(t.v());
        _result = std::move(a0);
      } else {
        const auto &[a0, a1] =
            std::get<typename STRefLoopHelpersMismatch::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_mt_obs_entry_in_MAdd{crane_raw(a1)});
        _stack.emplace_back(_call_mt_obs_entry{crane_raw(a0)});
      }
    } else if (std::holds_alternative<_after_ml_obs_in_MAdd>(_popped)) {
      auto _f = std::move(std::get<_after_ml_obs_in_MAdd>(_popped));
      _stack.pop_back();
      auto _once1 = _f._tmp2 * UINT64_C(5) + _result;
      _result = _once1 % UINT64_C(10007);
    } else if (std::holds_alternative<_after_ml_obs_in_MCons>(_popped)) {
      auto _f = std::move(std::get<_after_ml_obs_in_MCons>(_popped));
      _stack.pop_back();
      auto _once2 = _f._tmp4 * UINT64_C(3) + _result;
      _result = _once2 % UINT64_C(10007);
    } else if (std::holds_alternative<_after_mt_obs_entry_in_MAdd>(_popped)) {
      auto _f = std::move(std::get<_after_mt_obs_entry_in_MAdd>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mlist &a1 = *_f.a1;
      _stack.emplace_back(_after_ml_obs_in_MAdd{_result});
      _stack.emplace_back(_call{&a1});
    } else {
      auto _f = std::move(std::get<_after_mt_obs_entry_in_MCons>(_popped));
      _stack.pop_back();
      const STRefLoopHelpersMismatch::mlist &a10 = *_f.a10;
      _stack.emplace_back(_after_ml_obs_in_MCons{_result});
      _stack.emplace_back(_call{&a10});
    }
  }
  return _result;
}

uint64_t
STRefLoopHelpersMismatch::r7_obs(const STRefLoopHelpersMismatch::big7 &r) {
  auto _once1 =
      r.r7a + (r.r7b ? UINT64_C(100) : UINT64_C(0)) +
      r.r7c.template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0)) *
      UINT64_C(3) +
      [&]() -> uint64_t {
        if (r.r7d.has_value()) {
          const uint64_t &n = *r.r7d;
          return n * 7 + 1;
        } else {
          return 0;
        }
      }() + BinInt::to_nat(BinInt::abs(r.r7e)) * 11 + r.r7f.px * UINT64_C(13) +
       r.r7g.tree_obs();
  return _once1 % UINT64_C(10007);
}

uint64_t STRefLoopHelpersMismatch::obs_t(uint64_t v) { return v % 1000; }

uint64_t STRefLoopHelpersMismatch::obs_list(const List<uint64_t> &l) {
  return l.template fold_left<uint64_t>(
      [](uint64_t s, uint64_t v) {
        auto _once1 = s * 7 + obs_t(v);
        return _once1 % UINT64_C(1000);
      },
      UINT64_C(0));
}

std::shared_ptr<std::vector<uint64_t>>
STRefLoopHelpersMismatch::mk_arr(uint64_t v) {
  return crane::st::make_filled<std::shared_ptr<std::vector<uint64_t>>>(3uz, v);
}

std::shared_ptr<std::vector<uint64_t>>
STRefLoopHelpersMismatch::pick_arr(bool b,
                                   std::shared_ptr<std::vector<uint64_t>> x,
                                   std::shared_ptr<std::vector<uint64_t>> y) {
  if (b) {
    return x;
  }
  return y;
}

uint64_t STRefLoopHelpersMismatch::st_1() {
  uint64_t r0 = 0;
  auto h5 = [&](uint64_t k6, uint64_t acc7) -> uint64_t {
    // Explicit stack replaces the non-tail recursion of h5: _call frames are
    // pending calls, _after frames resume a caller.
    struct _call {
      uint64_t acc7;
      uint64_t k6;
    };

    struct _after_h5_in_S {};

    using _frame = std::variant<_call, _after_h5_in_S>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{acc7, k6});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        uint64_t acc7 = _f.acc7;
        uint64_t k6 = _f.k6;
        if (k6 <= 0) {
          auto _once1 = acc7 * 9;
          _result = _once1 % UINT64_C(97);
        } else {
          uint64_t km10 = k6 - 1;
          _stack.emplace_back(_after_h5_in_S{});
          _stack.emplace_back(_call{km10, km10});
        }
      } else {
        auto _f = std::move(std::get<_after_h5_in_S>(_popped));
        _stack.pop_back();
        uint64_t w12 = _result;
        r0 = w12;
        auto _once2 = w12 + 7;
        _result = _once2 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y13 = h5(UINT64_C(4), UINT64_C(9));
  uint64_t y14 = h5(UINT64_C(1), std::sub_sat(y13, UINT64_C(3)));
  auto h15 = [&](uint64_t k16) -> uint64_t {
    // Explicit stack replaces the non-tail recursion of h15: _call frames are
    // pending calls, _after frames resume a caller.
    struct _call {
      uint64_t _x0;
      uint64_t k16;
    };

    struct _after_h15_in_S {};

    using _frame = std::variant<_call, _after_h15_in_S>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{y13, k16});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        uint64_t y13 = _f._x0;
        uint64_t k16 = _f.k16;
        if (k16 <= 0) {
          _result = y13;
        } else {
          uint64_t km20 = k16 - 1;
          _stack.emplace_back(_after_h15_in_S{});
          auto _once5 = 6 * y14;
          _stack.emplace_back(_call{
              std::min(_once5 % UINT64_C(97), std::sub_sat(y14, UINT64_C(9))),
              km20});
        }
      } else {
        auto _f = std::move(std::get<_after_h15_in_S>(_popped));
        _stack.pop_back();
        uint64_t w22 = _result;
        r0 = w22;
        auto _once6 = w22 + std::sub_sat(y14, UINT64_C(9));
        _result = _once6 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y23 = h15(UINT64_C(4));
  r0 = UINT64_C(4);
  auto _once7 = y14 + std::min(y14, y14);
  r0 = (_once7 % UINT64_C(1000));
  uint64_t _lc1_k25 = 2;
  auto _once8 = y23 + y23;
  uint64_t _lc1_acc26 = _once8 % UINT64_C(1000);

  // Explicit stack replaces the non-tail recursion of h24: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    uint64_t acc26;
    uint64_t k25;
  };

  struct _after_h24_in_S {};

  using _frame = std::variant<_call, _after_h24_in_S>;
  uint64_t _lc1_result{};
  crane::small_vector<_frame> _lc1_stack;
  _lc1_stack.emplace_back(_call{_lc1_acc26, _lc1_k25});
  while (!_lc1_stack.empty()) {
    _frame &_popped = _lc1_stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _lc1_stack.pop_back();
      uint64_t _lc1_acc26 = _f.acc26;
      uint64_t _lc1_k25 = _f.k25;
      if (_lc1_k25 <= 0) {
        _lc1_result = _lc1_acc26;
      } else {
        uint64_t km28 = _lc1_k25 - 1;
        auto _once9 = 5 * y13;
        auto _once10 = 2 + y14;
        uint64_t r29 = std::sub_sat<uint64_t>(_once10 % UINT64_C(1000),
                                              _once9 % UINT64_C(97));
        auto h30 =
            [&](uint64_t k31, uint64_t acc32, uint64_t *p33_view) -> uint64_t {
              // Loop replaces the tail recursion: each recursive call updates
              // the loop variables.
              while (true) {
                if (k31 <= 0) {
                  return std::min(y23, UINT64_C(6));
                } else {
                  uint64_t km34 = k31 - 1;
                  uint64_t _x2 = *p33_view;
                  uint64_t x38 = *p33_view;
                  *p33_view = UINT64_C(2);
                  auto _once11 = x38 + x38;
                  *p33_view = (_once11 % UINT64_C(1000));
                  auto _once12 = acc32 + 5;
                  acc32 = _once12 % UINT64_C(1000);
                  k31 = km34;
                }
              }
            };
        uint64_t y39 = h30(UINT64_C(5), UINT64_C(9), &r0);
        auto _once13 = y39 + y13;
        uint64_t _x2 = h30(UINT64_C(0), _once13 % UINT64_C(1000), &r29);
        _lc1_stack.emplace_back(_after_h24_in_S{});
        auto _once14 = 0 * y23;
        auto _once15 = _lc1_acc26 + _once14 % UINT64_C(97);
        _lc1_stack.emplace_back(_call{_once15 % UINT64_C(1000), km28});
      }
    } else {
      auto _f = std::move(std::get<_after_h24_in_S>(_popped));
      _lc1_stack.pop_back();
      r0 = _lc1_result;
      auto _once16 = _lc1_result + 1;
      _lc1_result = _once16 % UINT64_C(1000);
    }
  }
  return _lc1_result;
}
