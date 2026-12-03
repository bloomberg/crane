#include "st_nested_fix_mismatch.h"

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

StNestedFixMismatch::stream StNestedFixMismatch::sconst(uint64_t n) {
  return stream::lazy_([=]() mutable -> StNestedFixMismatch::stream::SCons {
    return {n, sconst(n)};
  });
}

StNestedFixMismatch::stream StNestedFixMismatch::sfrom(uint64_t n) {
  return stream::lazy_([=]() mutable -> StNestedFixMismatch::stream::SCons {
    return {n, sfrom(n + 1)};
  });
}

StNestedFixMismatch::stream
StNestedFixMismatch::smap(const crane::fn<uint64_t(uint64_t)> &f,
                          const StNestedFixMismatch::stream &s) {
  const auto &[x, r] = std::get<StNestedFixMismatch::stream::SCons>(s.v());
  return stream::lazy_(
      [=, f = f]() mutable -> StNestedFixMismatch::stream::SCons {
        return {f(x), smap(f, r)};
      });
}

List<uint64_t>
StNestedFixMismatch::stake(uint64_t k, const StNestedFixMismatch::stream &s) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  StNestedFixMismatch::stream cur_s = s;
  while (k != 0) {
    const auto &[x, r] =
        std::get<StNestedFixMismatch::stream::SCons>(cur_s.v());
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

uint64_t StNestedFixMismatch::shd(const StNestedFixMismatch::stream &s) {
  const auto &[x, _] = std::get<StNestedFixMismatch::stream::SCons>(s.v());
  return x;
}

StNestedFixMismatch::st<std::monostate> StNestedFixMismatch::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

StNestedFixMismatch::stream
StNestedFixMismatch::stl(const StNestedFixMismatch::stream &s) {
  const auto &[_, r] = std::get<StNestedFixMismatch::stream::SCons>(s.v());
  return r;
}

uint64_t StNestedFixMismatch::mt_obs(const StNestedFixMismatch::mterm &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const StNestedFixMismatch::mterm *t;
  };

  struct _call_ml_obs_entry {
    const StNestedFixMismatch::mlist *l;
  };

  struct _after_first_mt_obs {
    const StNestedFixMismatch::mlist *l;
  };

  struct _after_second_ml_obs_entry {
    uint64_t mt_obs_a;
  };

  struct _after_first_mt_obs_in_MCons {
    const StNestedFixMismatch::mlist *r;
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
      const StNestedFixMismatch::mterm &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<StNestedFixMismatch::mterm::MLit>(t.v())) {
        const auto &[n] = std::get<StNestedFixMismatch::mterm::MLit>(t.v());
        _result = std::move(n);
      } else {
        const auto &[a, l] = std::get<StNestedFixMismatch::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_first_mt_obs{l.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_call_ml_obs_entry>(_popped)) {
      const StNestedFixMismatch::mlist &l =
          *std::get<_call_ml_obs_entry>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<StNestedFixMismatch::mlist::MNil>(l.v())) {
        _result = 1;
      } else {
        const auto &[t0, r] =
            std::get<StNestedFixMismatch::mlist::MCons>(l.v());
        _stack.emplace_back(_after_first_mt_obs_in_MCons{r.get()});
        _stack.emplace_back(_call{t0.get()});
      }
    } else if (std::holds_alternative<_after_first_mt_obs>(_popped)) {
      const StNestedFixMismatch::mlist &l =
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
      const StNestedFixMismatch::mlist &r =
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

uint64_t StNestedFixMismatch::ml_obs(const StNestedFixMismatch::mlist &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const StNestedFixMismatch::mlist *l;
  };

  struct _call_mt_obs_entry {
    const StNestedFixMismatch::mterm *t;
  };

  struct _after_first_mt_obs_entry {
    const StNestedFixMismatch::mlist *r;
  };

  struct _after_second_ml_obs {
    uint64_t mt_obs_entry_t;
  };

  struct _after_first_mt_obs_entry_in_MAdd {
    const StNestedFixMismatch::mlist *l0;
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
      const StNestedFixMismatch::mlist &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<StNestedFixMismatch::mlist::MNil>(l.v())) {
        _result = 1;
      } else {
        const auto &[t, r] = std::get<StNestedFixMismatch::mlist::MCons>(l.v());
        _stack.emplace_back(_after_first_mt_obs_entry{r.get()});
        _stack.emplace_back(_call_mt_obs_entry{t.get()});
      }
    } else if (std::holds_alternative<_call_mt_obs_entry>(_popped)) {
      const StNestedFixMismatch::mterm &t =
          *std::get<_call_mt_obs_entry>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<StNestedFixMismatch::mterm::MLit>(t.v())) {
        const auto &[n] = std::get<StNestedFixMismatch::mterm::MLit>(t.v());
        _result = std::move(n);
      } else {
        const auto &[a, l0] = std::get<StNestedFixMismatch::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_first_mt_obs_entry_in_MAdd{l0.get()});
        _stack.emplace_back(_call_mt_obs_entry{a.get()});
      }
    } else if (std::holds_alternative<_after_first_mt_obs_entry>(_popped)) {
      const StNestedFixMismatch::mlist &r =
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
      const StNestedFixMismatch::mlist &l0 =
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

uint64_t StNestedFixMismatch::r7_obs(const StNestedFixMismatch::big7 &r) {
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

uint64_t StNestedFixMismatch::g1(const uint64_t *, std::span<uint64_t> q,
                                 uint64_t acc, uint64_t) {
  auto add1 = std::sub_sat(UINT64_C(6), acc) + std::sub_sat(UINT64_C(9), acc);
  uint64_t x1 = add1 % UINT64_C(1000);
  auto mul1 = 3 * x1;
  auto modulo1 = mul1 % UINT64_C(97);
  auto sub1 = std::sub_sat(x1, UINT64_C(4));
  auto modulo2 = sub1 % UINT64_C(3);
  auto modulo3 = modulo1 % UINT64_C(3);
  std::swap(q[modulo2], q[modulo3]);
  auto add2 = 5 + x1;
  auto mul2 = add2 % UINT64_C(1000) * acc;
  return mul2 % UINT64_C(97);
}

uint64_t StNestedFixMismatch::st_2() {
  std::shared_ptr<uint64_t> r0 = std::make_shared<uint64_t>(9);
  std::shared_ptr<std::vector<uint64_t>> a0 =
      std::make_shared<std::vector<uint64_t>>(3, 8);
  auto h25 = [&](uint64_t k26, uint64_t acc27) -> uint64_t {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t acc27;
      uint64_t k26;
    };

    struct _after_h25 {};

    using _frame = std::variant<_call, _after_h25>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{acc27, k26});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [acc27, k26] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (k26 == 0) {
          _result = 0;
        } else {
          uint64_t km29 = k26 - 1;
          *r0 = km29;
          _stack.emplace_back(_after_h25{});
          _stack.emplace_back(_call{km29, km29});
        }
      } else {
        _stack.pop_back();
        uint64_t w31 = _result;
        *r0 = w31;
        auto mul1 = UINT64_C(20);
        auto add1 = w31 + mul1 % UINT64_C(97);
        _result = add1 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y32 = h25(UINT64_C(4), UINT64_C(1));
  auto h33 = [&](uint64_t k34, uint64_t acc35) -> uint64_t {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t acc35;
      uint64_t k34;
    };

    struct _after_h33 {
      uint64_t km37;
    };

    using _frame = std::variant<_call, _after_h33>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{acc35, k34});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [acc35, k34] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (k34 == 0) {
          auto add2 = UINT64_C(2) + acc35;
          _result = add2 % UINT64_C(1000);
        } else {
          uint64_t km37 = k34 - 1;
          auto mul2 = y32 * 1;
          auto modulo1 = mul2 % UINT64_C(97);
          auto min1 = std::min(UINT64_C(7), acc35);
          auto modulo2 = min1 % UINT64_C(3);
          auto modulo3 = modulo1 % UINT64_C(3);
          std::swap((*a0)[modulo2], (*a0)[modulo3]);
          uint64_t z38 = [&]() -> uint64_t {
            if (UINT64_C(1) < UINT64_C(5)) {
              auto h39 = [&](uint64_t k40, uint64_t,
                             const std::shared_ptr<uint64_t> &) -> uint64_t {
                while (k40 != 0) {
                  --k40;
                }
                auto mul3 = km37 * km37;
                return mul3 % UINT64_C(97);
              };
              uint64_t y45 =
                  h39(UINT64_C(2), std::sub_sat<uint64_t>(acc35, 3), r0);
              auto add3 = acc35 + y45;
              h39(UINT64_C(5), add3 % UINT64_C(1000), r0);
              *r0 = y32;
              auto mul4 = 3 * km37;
              uint64_t _x1 = mul4 % UINT64_C(97);
              uint64_t x48 = *r0;
              auto h49 = [&](uint64_t k50, uint64_t _x2,
                             uint64_t *p52_view) -> uint64_t {
                // _stack holds the calls still to run and the work left after
                // each.
                struct _call {
                  uint64_t _x2;
                  uint64_t k50;
                };

                struct _after_h49 {};

                using _frame = std::variant<_call, _after_h49>;
                uint64_t _result{};
                crane::small_vector<_frame> _stack;
                _stack.emplace_back(_call{_x2, k50});
                while (!_stack.empty()) {
                  _frame &_popped = _stack.back();
                  if (std::holds_alternative<_call>(_popped)) {
                    auto [_x2, k50] = std::move(std::get<_call>(_popped));
                    _stack.pop_back();
                    if (k50 == 0) {
                      auto add4 = UINT64_C(15);
                      _result = add4 % UINT64_C(1000);
                    } else {
                      uint64_t km53 = k50 - 1;
                      _stack.emplace_back(_after_h49{});
                      auto add8 = y45 + x48;
                      _stack.emplace_back(_call{
                          std::sub_sat<uint64_t>(0, add8 % UINT64_C(1000)),
                          km53});
                    }
                  } else {
                    _stack.pop_back();
                    uint64_t w56 = _result;
                    *p52_view = w56;
                    auto add9 = w56 + std::sub_sat(x48, UINT64_C(1));
                    _result = add9 % UINT64_C(1000);
                  }
                }
                return _result;
              };
              return h49(UINT64_C(2), std::min(y32, UINT64_C(0)), &*r0);
            }
            if (acc35 < (km37 + 6) % 1000) {
              auto add10 = 6 + km37;
              uint64_t y57 = ST::for_each_with<uint64_t, uint64_t>(
                  ListDef::seq(0, 2), add10 % UINT64_C(1000), [=](uint64_t _x0,
                                                                  uint64_t _x1)
                      -> uint64_t { return g1(&*r0, *a0, _x0, _x1); });
              auto h58 = [&](uint64_t k59, uint64_t acc60,
                             const std::shared_ptr<uint64_t> &) -> uint64_t {
                while (k59 != 0) {
                  uint64_t _x0 = g1(&*r0, *a0, std::min(y57, acc35),
                                    std::sub_sat(y32, UINT64_C(2)));
                  auto mul5 =
                      std::sub_sat(km37, UINT64_C(1)) * std::min(acc60, y57);
                  *r0 = mul5 % UINT64_C(97);
                  acc60 = 0;
                  --k59;
                }
                auto add11 = acc35 + y57;
                return add11 % UINT64_C(1000);
              };
              return h58(UINT64_C(5), std::sub_sat(UINT64_C(0), y57), r0);
            }
            auto add12 = acc35 + km37;
            uint64_t y64 = ST::for_each_with<uint64_t, uint64_t>(
                List<uint64_t>::cons(0, List<uint64_t>::nil()),
                add12 % UINT64_C(1000),
                [=](uint64_t _x0, uint64_t _x1) -> uint64_t {
                  return g1(&*r0, *a0, _x0, _x1);
                });
            auto h65 = [&](uint64_t k66, uint64_t,
                           std::span<uint64_t> q68_view) -> uint64_t {
              while (k66 != 0) {
                uint64_t km69 = k66 - 1;
                auto mul6 = UINT64_C(21);
                auto add14 = y64 + mul6 % UINT64_C(97);
                auto modulo4 = km69 % 3;
                auto modulo5 = add14 % UINT64_C(1000);
                q68_view[modulo4] = modulo5;
                k66 = km69;
              }
              auto add13 = y64 + y64;
              return add13 % UINT64_C(1000);
            };
            uint64_t y71 = h65(UINT64_C(4), UINT64_C(8), *a0);
            *r0 = y71;
            auto add15 = std::sub_sat<uint64_t>(acc35, y32) +
                         std::sub_sat(UINT64_C(3), y71);
            return add15 % UINT64_C(1000);
          }();
          auto h73 = [&](uint64_t k74, uint64_t acc75,
                         const std::shared_ptr<uint64_t> &) -> uint64_t {
            while (k74 != 0) {
              auto mul7 = 0 * z38;
              auto add16 = z38 + acc75;
              uint64_t x78 = std::sub_sat<uint64_t>(add16 % UINT64_C(1000),
                                                    mul7 % UINT64_C(97));
              acc75 = x78;
              --k74;
            }
            return 0;
          };
          auto add17 = acc35 + acc35;
          uint64_t _x0 = h73(UINT64_C(3), add17 % UINT64_C(1000), r0);
          _stack.emplace_back(_after_h33{km37});
          _stack.emplace_back(_call{z38, km37});
        }
      } else {
        auto [km37] = std::move(std::get<_after_h33>(_popped));
        _stack.pop_back();
        uint64_t w80 = std::move(_result);
        auto add18 = w80 + km37;
        _result = add18 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y81 = h33(UINT64_C(2), y32);
  uint64_t _x = [&]() -> uint64_t {
    if (std::sub_sat(y32, UINT64_C(6)) < std::sub_sat(UINT64_C(2), y81)) {
      uint64_t x83 = *r0;
      uint64_t x84 = *r0;
      *r0 = UINT64_C(0);
      auto add19 = x84 + x84;
      *r0 = add19 % UINT64_C(1000);
      uint64_t x85 = *r0;
      uint64_t x86 = *r0;
      auto add20 = x83 + 8;
      *r0 = add20 % UINT64_C(1000);
      auto add21 = x85 + x86;
      *r0 = add21 % UINT64_C(1000);
      auto mul8 = x84 * x84;
      auto add22 = mul8 % UINT64_C(97) + UINT64_C(0);
      return add22 % UINT64_C(1000);
    }
    auto h87 =
        [&](uint64_t k88, uint64_t acc89, uint64_t *p90_view) -> uint64_t {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            uint64_t acc89;
            uint64_t k88;
          };

          struct _after_h87 {
            uint64_t x93;
          };

          using _frame = std::variant<_call, _after_h87>;
          uint64_t _result{};
          crane::small_vector<_frame> _stack;
          _stack.emplace_back(_call{acc89, k88});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              auto [acc89, k88] = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              if (k88 == 0) {
                auto mul9 = acc89 * y81;
                _result = mul9 % UINT64_C(97);
              } else {
                uint64_t km91 = k88 - 1;
                uint64_t r92 = km91;
                uint64_t x93 = *p90_view;
                uint64_t x94 = r92;
                auto add23 = x94 + km91;
                *p90_view = add23 % UINT64_C(1000);
                auto add24 = x94 + x93;
                r92 = add24 % UINT64_C(1000);
                _stack.emplace_back(_after_h87{x93});
                auto mul10 = 1 * y81;
                auto add25 = mul10 % UINT64_C(97) + x94;
                _stack.emplace_back(_call{add25 % UINT64_C(1000), km91});
              }
            } else {
              auto [x93] = std::move(std::get<_after_h87>(_popped));
              _stack.pop_back();
              uint64_t w95 = _result;
              auto add26 = w95 + x93;
              _result = add26 % UINT64_C(1000);
            }
          }
          return _result;
        };
    auto add27 = 5 + y81;
    uint64_t y96 = h87(UINT64_C(3), add27 % UINT64_C(1000), &*r0);
    auto add28 = UINT64_C(8);
    uint64_t y97 = h87(UINT64_C(0), add28 % UINT64_C(1000), &*r0);
    auto h98 =
        [&](uint64_t k99, uint64_t acc100,
            const std::shared_ptr<uint64_t> &p101,
            const std::shared_ptr<std::vector<uint64_t>> &q102) -> uint64_t {
          while (k99 != 0) {
            uint64_t km103 = k99 - 1;
            auto h104 = [&](uint64_t k105, uint64_t acc106, uint64_t *p107_view,
                            const std::shared_ptr<std::vector<uint64_t>> &)
                -> uint64_t {
              // _stack holds the calls still to run and the work left after
              // each.
              struct _call {
                uint64_t acc106;
                uint64_t k105;
              };

              struct _after_h104 {};

              using _frame = std::variant<_call, _after_h104>;
              uint64_t _result{};
              crane::small_vector<_frame> _stack;
              _stack.emplace_back(_call{acc106, k105});
              while (!_stack.empty()) {
                _frame &_popped = _stack.back();
                if (std::holds_alternative<_call>(_popped)) {
                  auto [acc106, k105] = std::move(std::get<_call>(_popped));
                  _stack.pop_back();
                  if (k105 == 0) {
                    _result = km103;
                  } else {
                    uint64_t km109 = k105 - 1;
                    auto add29 = y97 + acc106;
                    auto add30 = acc100 + add29 % UINT64_C(1000);
                    *p107_view = add30 % UINT64_C(1000);
                    _stack.emplace_back(_after_h104{});
                    auto mul12 = UINT64_C(24);
                    _stack.emplace_back(_call{mul12 % UINT64_C(97), km109});
                  }
                } else {
                  _stack.pop_back();
                  uint64_t w110 = _result;
                  *p107_view = w110;
                  auto add31 = w110 + std::sub_sat(acc100, UINT64_C(7));
                  _result = add31 % UINT64_C(1000);
                }
              }
              return _result;
            };
            uint64_t _x = h104(UINT64_C(5), y96, &*p101, q102);
            auto add32 = UINT64_C(7);
            uint64_t _x0 =
                h104(UINT64_C(5), add32 % UINT64_C(1000), &*r0, q102);
            uint64_t _x1 = *r0;
            uint64_t x114 = *r0;
            *r0 = UINT64_C(7);
            auto add33 = x114 + x114;
            *r0 = add33 % UINT64_C(1000);
            auto mul13 = UINT64_C(56);
            auto modulo6 = mul13 % UINT64_C(97);
            auto sub1 = std::sub_sat(UINT64_C(8), y32);
            auto modulo7 = sub1 % UINT64_C(3);
            auto modulo8 = modulo6 % UINT64_C(3);
            std::swap((*q102)[modulo7], (*q102)[modulo8]);
            auto add34 = km103 + std::sub_sat(y81, y96);
            acc100 = add34 % UINT64_C(1000);
            k99 = km103;
          }
          auto mul11 = y32 * 6;
          return mul11 % UINT64_C(97);
        };
    uint64_t y115 = h98(UINT64_C(5), y81, r0, a0);
    auto mul14 = 3 * y115;
    return std::sub_sat<uint64_t>(mul14 % UINT64_C(97), 8);
  }();
  return y81;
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
