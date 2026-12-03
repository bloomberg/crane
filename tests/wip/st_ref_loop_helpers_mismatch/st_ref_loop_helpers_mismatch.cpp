#include "st_ref_loop_helpers_mismatch.h"

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      1);
}

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Pos::to_nat(p);
  } else {
    return 0;
  }
}

Z BinInt::abs(const Z &z) {
  if (std::holds_alternative<Z::Z0>(z.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Z::zpos(p);
  } else {
    const auto &[p] = std::get<Z::Zneg>(z.v());
    return Z::zpos(p);
  }
}

STRefLoopHelpersMismatch::stream STRefLoopHelpersMismatch::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> STRefLoopHelpersMismatch::stream::SCons {
        return {n, sconst(n)};
      });
}

STRefLoopHelpersMismatch::stream STRefLoopHelpersMismatch::sfrom(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> STRefLoopHelpersMismatch::stream::SCons {
        return {n, sfrom(n + 1)};
      });
}

STRefLoopHelpersMismatch::stream
STRefLoopHelpersMismatch::smap(const crane::fn<uint64_t(uint64_t)> &f,
                               const STRefLoopHelpersMismatch::stream &s) {
  const auto &[x, r] = std::get<STRefLoopHelpersMismatch::stream::SCons>(s.v());
  return stream::lazy_(
      [=, f = f]() mutable -> STRefLoopHelpersMismatch::stream::SCons {
        return {f(x), smap(f, r)};
      });
}

List<uint64_t>
STRefLoopHelpersMismatch::stake(uint64_t k,
                                const STRefLoopHelpersMismatch::stream &s) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  STRefLoopHelpersMismatch::stream cur_s = s;
  while (k != 0) {
    const auto &[x, r] =
        std::get<STRefLoopHelpersMismatch::stream::SCons>(cur_s.v());
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_s = r;
    --k;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t
STRefLoopHelpersMismatch::shd(const STRefLoopHelpersMismatch::stream &s) {
  const auto &[x, _] = std::get<STRefLoopHelpersMismatch::stream::SCons>(s.v());
  return x;
}

STRefLoopHelpersMismatch::st<std::monostate>
STRefLoopHelpersMismatch::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

STRefLoopHelpersMismatch::stream
STRefLoopHelpersMismatch::stl(const STRefLoopHelpersMismatch::stream &s) {
  const auto &[_, r] = std::get<STRefLoopHelpersMismatch::stream::SCons>(s.v());
  return r;
}

uint64_t
STRefLoopHelpersMismatch::mt_obs(const STRefLoopHelpersMismatch::mterm &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const STRefLoopHelpersMismatch::mterm *t;
  };

  struct _call_ml_obs_entry {
    const STRefLoopHelpersMismatch::mlist *l;
  };

  struct _after_first_mt_obs {
    const STRefLoopHelpersMismatch::mlist *l;
  };

  struct _after_second_ml_obs_entry {
    uint64_t mt_obs_a;
  };

  struct _after_first_mt_obs_in_MCons {
    const STRefLoopHelpersMismatch::mlist *r;
  };

  struct _after_second_ml_obs_entry_in_MCons {
    uint64_t mt_obs_t0;
  };

  using _frame =
      std::variant<_call, _call_ml_obs_entry, _after_first_mt_obs,
                   _after_second_ml_obs_entry, _after_first_mt_obs_in_MCons,
                   _after_second_ml_obs_entry_in_MCons>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const STRefLoopHelpersMismatch::mterm &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<STRefLoopHelpersMismatch::mterm::MLit>(t.v())) {
        const auto &[n] =
            std::get<STRefLoopHelpersMismatch::mterm::MLit>(t.v());
        _result = std::move(n);
      } else {
        const auto &[a, l] =
            std::get<STRefLoopHelpersMismatch::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_first_mt_obs{l.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_call_ml_obs_entry>(_popped)) {
      const STRefLoopHelpersMismatch::mlist &l =
          *std::get<_call_ml_obs_entry>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<STRefLoopHelpersMismatch::mlist::MNil>(l.v())) {
        _result = 1;
      } else {
        const auto &[t0, r] =
            std::get<STRefLoopHelpersMismatch::mlist::MCons>(l.v());
        _stack.emplace_back(_after_first_mt_obs_in_MCons{r.get()});
        _stack.emplace_back(_call{t0.get()});
      }
    } else if (std::holds_alternative<_after_first_mt_obs>(_popped)) {
      const STRefLoopHelpersMismatch::mlist &l =
          *std::get<_after_first_mt_obs>(_popped).l;
      _stack.pop_back();
      _stack.emplace_back(_after_second_ml_obs_entry{_result});
      _stack.emplace_back(_call_ml_obs_entry{&l});
    } else if (std::holds_alternative<_after_second_ml_obs_entry>(_popped)) {
      auto [mt_obs_a] =
          std::move(std::get<_after_second_ml_obs_entry>(_popped));
      _stack.pop_back();
      auto add1 = mt_obs_a * UINT64_C(5) + _result;
      _result = add1 % UINT64_C(10007);
    } else if (std::holds_alternative<_after_first_mt_obs_in_MCons>(_popped)) {
      const STRefLoopHelpersMismatch::mlist &r =
          *std::get<_after_first_mt_obs_in_MCons>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_ml_obs_entry_in_MCons{_result});
      _stack.emplace_back(_call_ml_obs_entry{&r});
    } else {
      auto [mt_obs_t0] =
          std::move(std::get<_after_second_ml_obs_entry_in_MCons>(_popped));
      _stack.pop_back();
      auto add2 = mt_obs_t0 * UINT64_C(3) + _result;
      _result = add2 % UINT64_C(10007);
    }
  }
  return _result;
}

uint64_t
STRefLoopHelpersMismatch::ml_obs(const STRefLoopHelpersMismatch::mlist &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const STRefLoopHelpersMismatch::mlist *l;
  };

  struct _call_mt_obs_entry {
    const STRefLoopHelpersMismatch::mterm *t;
  };

  struct _after_first_mt_obs_entry {
    const STRefLoopHelpersMismatch::mlist *r;
  };

  struct _after_second_ml_obs {
    uint64_t mt_obs_entry_t;
  };

  struct _after_first_mt_obs_entry_in_MAdd {
    const STRefLoopHelpersMismatch::mlist *l0;
  };

  struct _after_second_ml_obs_in_MAdd {
    uint64_t mt_obs_entry_a;
  };

  using _frame =
      std::variant<_call, _call_mt_obs_entry, _after_first_mt_obs_entry,
                   _after_second_ml_obs, _after_first_mt_obs_entry_in_MAdd,
                   _after_second_ml_obs_in_MAdd>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const STRefLoopHelpersMismatch::mlist &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<STRefLoopHelpersMismatch::mlist::MNil>(l.v())) {
        _result = 1;
      } else {
        const auto &[t, r] =
            std::get<STRefLoopHelpersMismatch::mlist::MCons>(l.v());
        _stack.emplace_back(_after_first_mt_obs_entry{r.get()});
        _stack.emplace_back(_call_mt_obs_entry{t.get()});
      }
    } else if (std::holds_alternative<_call_mt_obs_entry>(_popped)) {
      const STRefLoopHelpersMismatch::mterm &t =
          *std::get<_call_mt_obs_entry>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<STRefLoopHelpersMismatch::mterm::MLit>(t.v())) {
        const auto &[n] =
            std::get<STRefLoopHelpersMismatch::mterm::MLit>(t.v());
        _result = std::move(n);
      } else {
        const auto &[a, l0] =
            std::get<STRefLoopHelpersMismatch::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_first_mt_obs_entry_in_MAdd{l0.get()});
        _stack.emplace_back(_call_mt_obs_entry{a.get()});
      }
    } else if (std::holds_alternative<_after_first_mt_obs_entry>(_popped)) {
      const STRefLoopHelpersMismatch::mlist &r =
          *std::get<_after_first_mt_obs_entry>(_popped).r;
      _stack.pop_back();
      _stack.emplace_back(_after_second_ml_obs{_result});
      _stack.emplace_back(_call{&r});
    } else if (std::holds_alternative<_after_second_ml_obs>(_popped)) {
      auto [mt_obs_entry_t] =
          std::move(std::get<_after_second_ml_obs>(_popped));
      _stack.pop_back();
      auto add1 = mt_obs_entry_t * UINT64_C(3) + _result;
      _result = add1 % UINT64_C(10007);
    } else if (std::holds_alternative<_after_first_mt_obs_entry_in_MAdd>(
                   _popped)) {
      const STRefLoopHelpersMismatch::mlist &l0 =
          *std::get<_after_first_mt_obs_entry_in_MAdd>(_popped).l0;
      _stack.pop_back();
      _stack.emplace_back(_after_second_ml_obs_in_MAdd{_result});
      _stack.emplace_back(_call{&l0});
    } else {
      auto [mt_obs_entry_a] =
          std::move(std::get<_after_second_ml_obs_in_MAdd>(_popped));
      _stack.pop_back();
      auto add2 = mt_obs_entry_a * UINT64_C(5) + _result;
      _result = add2 % UINT64_C(10007);
    }
  }
  return _result;
}

uint64_t
STRefLoopHelpersMismatch::r7_obs(const STRefLoopHelpersMismatch::big7 &r) {
  auto add1 =
      r.r7a + (r.r7b ? UINT64_C(100) : UINT64_C(0)) +
      r.r7c.template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0)) *
      UINT64_C(3) +
      [&]() -> uint64_t {
        if (r.r7d.has_value()) {
          const uint64_t &n = *r.r7d;
          return n * UINT64_C(7) + UINT64_C(1);
        }
        return 0;
      }() + BinInt::to_nat(BinInt::abs(r.r7e)) * 11 + r.r7f.px * 13 +
       r.r7g.tree_obs();
  return add1 % UINT64_C(10007);
}

uint64_t STRefLoopHelpersMismatch::obs_t(uint64_t v) { return v % 1000; }

uint64_t STRefLoopHelpersMismatch::obs_list(const List<uint64_t> &l) {
  return l.template fold_left<uint64_t>(
      [](uint64_t s, uint64_t v) {
        auto add1 = s * 7 + obs_t(v);
        return add1 % UINT64_C(1000);
      },
      UINT64_C(0));
}

std::shared_ptr<std::vector<uint64_t>>
STRefLoopHelpersMismatch::mk_arr(uint64_t v) {
  return std::make_shared<std::vector<uint64_t>>(3, v);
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
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t acc7;
      uint64_t k6;
    };

    struct _after_h5 {};

    using _frame = std::variant<_call, _after_h5>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{acc7, k6});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [acc7, k6] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (k6 == 0) {
          auto mul1 = acc7 * UINT64_C(9);
          _result = mul1 % UINT64_C(97);
        } else {
          uint64_t km10 = k6 - 1;
          _stack.emplace_back(_after_h5{});
          _stack.emplace_back(_call{km10, km10});
        }
      } else {
        _stack.pop_back();
        uint64_t w12 = _result;
        r0 = w12;
        auto add1 = w12 + 7;
        _result = add1 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y13 = h5(UINT64_C(4), UINT64_C(9));
  uint64_t y14 = h5(UINT64_C(1), std::sub_sat(y13, UINT64_C(3)));
  auto h15 = [&](uint64_t k16, uint64_t _x0) -> uint64_t {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t _x0;
      uint64_t k16;
    };

    struct _after_h15 {};

    using _frame = std::variant<_call, _after_h15>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_x0, k16});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_x0, k16] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (k16 == 0) {
          _result = y13;
        } else {
          uint64_t km20 = k16 - 1;
          _stack.emplace_back(_after_h15{});
          auto mul2 = 6 * y14;
          _stack.emplace_back(_call{
              std::min(mul2 % UINT64_C(97), std::sub_sat(y14, UINT64_C(9))),
              km20});
        }
      } else {
        _stack.pop_back();
        uint64_t w22 = _result;
        r0 = w22;
        auto add4 = w22 + std::sub_sat(y14, UINT64_C(9));
        _result = add4 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y23 = h15(UINT64_C(4), y13);
  r0 = 4;
  auto add5 = y14 + std::min(y14, y14);
  r0 = add5 % UINT64_C(1000);
  uint64_t k25 = 2;
  auto add6 = y23 + y23;
  uint64_t acc26 = add6 % UINT64_C(1000);

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t acc26;
    uint64_t k25;
  };

  struct _after_h24 {};

  using _frame = std::variant<_call, _after_h24>;
  uint64_t _result0{};
  crane::small_vector<_frame> _stack0;
  _stack0.emplace_back(_call{acc26, k25});
  while (!_stack0.empty()) {
    _frame &_popped = _stack0.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [acc26, k25] = std::move(std::get<_call>(_popped));
      _stack0.pop_back();
      if (k25 == 0) {
        _result0 = acc26;
      } else {
        uint64_t km28 = k25 - 1;
        auto mul3 = 5 * y13;
        auto add7 = 2 + y14;
        uint64_t r29 =
            std::sub_sat<uint64_t>(add7 % UINT64_C(1000), mul3 % UINT64_C(97));
        auto h30 =
            [&](uint64_t k31, uint64_t acc32, uint64_t *p33_view) -> uint64_t {
              while (k31 != 0) {
                uint64_t _x2 = *p33_view;
                uint64_t x38 = *p33_view;
                *p33_view = 2;
                auto add8 = x38 + x38;
                *p33_view = add8 % UINT64_C(1000);
                auto add9 = acc32 + 5;
                acc32 = add9 % UINT64_C(1000);
                --k31;
              }
              return std::min(y23, UINT64_C(6));
            };
        uint64_t y39 = h30(UINT64_C(5), UINT64_C(9), &r0);
        auto add10 = y39 + y13;
        uint64_t _x2 = h30(UINT64_C(0), add10 % UINT64_C(1000), &r29);
        _stack0.emplace_back(_after_h24{});
        auto mul4 = 0 * y23;
        auto add11 = acc26 + mul4 % UINT64_C(97);
        _stack0.emplace_back(_call{add11 % UINT64_C(1000), km28});
      }
    } else {
      _stack0.pop_back();
      r0 = _result0;
      auto add12 = _result0 + 1;
      _result0 = add12 % UINT64_C(1000);
    }
  }
  return _result0;
}
