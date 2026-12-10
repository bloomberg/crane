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
      _result = (mt_obs_a * UINT64_C(5) + _result) % UINT64_C(10007);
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
      _result = (mt_obs_t0 * UINT64_C(3) + _result) % UINT64_C(10007);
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
      _result = (mt_obs_entry_t * UINT64_C(3) + _result) % UINT64_C(10007);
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
      _result = (mt_obs_entry_a * UINT64_C(5) + _result) % UINT64_C(10007);
    }
  }
  return _result;
}

uint64_t StNestedFixMismatch::r7_obs(const StNestedFixMismatch::big7 &r) {
  return (r.r7a + (r.r7b ? UINT64_C(100) : UINT64_C(0)) +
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
          }() +
          BinInt::to_nat(BinInt::abs(r.r7e)) * 11 + r.r7f.px * 13 +
          r.r7g.tree_obs()) %
         UINT64_C(10007);
}

uint64_t StNestedFixMismatch::g1(const uint64_t *, std::span<uint64_t> q,
                                 uint64_t acc, uint64_t) {
  uint64_t x1 = (crane::saturating_sub(UINT64_C(6), acc) +
                 crane::saturating_sub(UINT64_C(9), acc)) %
                1000;
  uint64_t modulo1 = crane::saturating_sub(x1, UINT64_C(4)) % 3;
  uint64_t modulo2 = 3 * x1 % 97 % 3;
  std::swap(q[modulo1], q[modulo2]);
  return (5 + x1) % 1000 * acc % 97;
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
        _result = (w31 + UINT64_C(20) % UINT64_C(97)) % UINT64_C(1000);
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
          _result = (UINT64_C(2) + acc35) % UINT64_C(1000);
        } else {
          uint64_t km37 = k34 - 1;
          uint64_t modulo1 = std::min(UINT64_C(7), acc35) % UINT64_C(3);
          uint64_t modulo2 = y32 * 1 % 97 % 3;
          std::swap((*a0)[modulo1], (*a0)[modulo2]);
          uint64_t z38 = [&]() -> uint64_t {
            if (UINT64_C(1) < UINT64_C(5)) {
              auto h39 = [&](uint64_t k40, uint64_t,
                             const std::shared_ptr<uint64_t> &) -> uint64_t {
                while (k40 != 0) {
                  --k40;
                }
                return km37 * km37 % 97;
              };
              uint64_t y45 = h39(UINT64_C(2),
                                 crane::saturating_sub<uint64_t>(acc35, 3), r0);
              h39(UINT64_C(5), (acc35 + y45) % UINT64_C(1000), r0);
              *r0 = y32;
              uint64_t _x1 = 3 * km37 % 97;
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
                      _result = UINT64_C(15) % UINT64_C(1000);
                    } else {
                      uint64_t km53 = k50 - 1;
                      _stack.emplace_back(_after_h49{});
                      _stack.emplace_back(
                          _call{crane::saturating_sub(UINT64_C(0),
                                                      (y45 + x48) % 1000),
                                km53});
                    }
                  } else {
                    _stack.pop_back();
                    uint64_t w56 = _result;
                    *p52_view = w56;
                    _result =
                        (w56 + crane::saturating_sub(x48, UINT64_C(1))) % 1000;
                  }
                }
                return _result;
              };
              return h49(UINT64_C(2), std::min(y32, UINT64_C(0)), &*r0);
            }
            if (acc35 < (km37 + 6) % 1000) {
              uint64_t y57 = ST::for_each_with<uint64_t, uint64_t>(
                  ListDef::seq(0, 2), (6 + km37) % 1000, [=](uint64_t _x0,
                                                             uint64_t _x1)
                      -> uint64_t { return g1(&*r0, *a0, _x0, _x1); });
              auto h58 = [&](uint64_t k59, uint64_t acc60,
                             const std::shared_ptr<uint64_t> &) -> uint64_t {
                while (k59 != 0) {
                  uint64_t _x0 = g1(&*r0, *a0, std::min(y57, acc35),
                                    crane::saturating_sub(y32, UINT64_C(2)));
                  *r0 = crane::saturating_sub(km37, UINT64_C(1)) *
                        std::min(acc60, y57) % UINT64_C(97);
                  acc60 = 0;
                  --k59;
                }
                return (acc35 + y57) % UINT64_C(1000);
              };
              return h58(UINT64_C(5), crane::saturating_sub(UINT64_C(0), y57),
                         r0);
            }
            uint64_t y64 = ST::for_each_with<uint64_t, uint64_t>(
                List<uint64_t>::cons(0, List<uint64_t>::nil()),
                (acc35 + km37) % UINT64_C(1000),
                [=](uint64_t _x0, uint64_t _x1) -> uint64_t {
                  return g1(&*r0, *a0, _x0, _x1);
                });
            auto h65 = [&](uint64_t k66, uint64_t,
                           std::span<uint64_t> q68_view) -> uint64_t {
              while (k66 != 0) {
                uint64_t km69 = k66 - 1;
                uint64_t modulo3 = km69 % 3;
                uint64_t modulo4 =
                    (y64 + UINT64_C(21) % UINT64_C(97)) % UINT64_C(1000);
                q68_view[modulo3] = modulo4;
                k66 = km69;
              }
              return (y64 + y64) % 1000;
            };
            uint64_t y71 = h65(UINT64_C(4), UINT64_C(8), *a0);
            *r0 = y71;
            return (crane::saturating_sub<uint64_t>(acc35, y32) +
                    crane::saturating_sub(UINT64_C(3), y71)) %
                   1000;
          }();
          auto h73 = [&](uint64_t k74, uint64_t acc75,
                         const std::shared_ptr<uint64_t> &) -> uint64_t {
            while (k74 != 0) {
              uint64_t x78 =
                  crane::saturating_sub((z38 + acc75) % 1000, 0 * z38 % 97);
              acc75 = x78;
              --k74;
            }
            return 0;
          };
          uint64_t _x0 = h73(UINT64_C(3), (acc35 + acc35) % UINT64_C(1000), r0);
          _stack.emplace_back(_after_h33{km37});
          _stack.emplace_back(_call{z38, km37});
        }
      } else {
        auto [km37] = std::move(std::get<_after_h33>(_popped));
        _stack.pop_back();
        uint64_t w80 = std::move(_result);
        _result = (w80 + km37) % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y81 = h33(UINT64_C(2), y32);
  uint64_t _x = [&]() -> uint64_t {
    if (crane::saturating_sub(y32, UINT64_C(6)) <
        crane::saturating_sub(UINT64_C(2), y81)) {
      uint64_t x83 = *r0;
      uint64_t x84 = *r0;
      *r0 = UINT64_C(0);
      *r0 = (x84 + x84) % 1000;
      uint64_t x85 = *r0;
      uint64_t x86 = *r0;
      *r0 = (x83 + 8) % 1000;
      *r0 = (x85 + x86) % 1000;
      return (x84 * x84 % 97 + 0) % 1000;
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
                _result = acc89 * y81 % UINT64_C(97);
              } else {
                uint64_t km91 = k88 - 1;
                uint64_t r92 = km91;
                uint64_t x93 = *p90_view;
                uint64_t x94 = r92;
                *p90_view = (x94 + km91) % 1000;
                r92 = (x94 + x93) % 1000;
                _stack.emplace_back(_after_h87{x93});
                _stack.emplace_back(_call{(1 * y81 % 97 + x94) % 1000, km91});
              }
            } else {
              auto [x93] = std::move(std::get<_after_h87>(_popped));
              _stack.pop_back();
              uint64_t w95 = _result;
              _result = (w95 + x93) % UINT64_C(1000);
            }
          }
          return _result;
        };
    uint64_t y96 = h87(UINT64_C(3), (5 + y81) % 1000, &*r0);
    uint64_t y97 = h87(UINT64_C(0), UINT64_C(8) % UINT64_C(1000), &*r0);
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
                    *p107_view = (acc100 + (y97 + acc106) % UINT64_C(1000)) %
                                 UINT64_C(1000);
                    _stack.emplace_back(_after_h104{});
                    _stack.emplace_back(
                        _call{UINT64_C(24) % UINT64_C(97), km109});
                  }
                } else {
                  _stack.pop_back();
                  uint64_t w110 = _result;
                  *p107_view = w110;
                  _result =
                      (w110 + crane::saturating_sub(acc100, UINT64_C(7))) %
                      1000;
                }
              }
              return _result;
            };
            uint64_t _x = h104(UINT64_C(5), y96, &*p101, q102);
            uint64_t _x0 =
                h104(UINT64_C(5), UINT64_C(7) % UINT64_C(1000), &*r0, q102);
            uint64_t _x1 = *r0;
            uint64_t x114 = *r0;
            *r0 = UINT64_C(7);
            *r0 = (x114 + x114) % 1000;
            uint64_t modulo5 = crane::saturating_sub(UINT64_C(8), y32) % 3;
            uint64_t modulo6 = UINT64_C(56) % UINT64_C(97) % UINT64_C(3);
            std::swap((*q102)[modulo5], (*q102)[modulo6]);
            acc100 = (km103 + crane::saturating_sub(y81, y96)) % 1000;
            k99 = km103;
          }
          return y32 * 6 % 97;
        };
    uint64_t y115 = h98(UINT64_C(5), y81, r0, a0);
    return crane::saturating_sub(3 * y115 % 97, UINT64_C(8));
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
