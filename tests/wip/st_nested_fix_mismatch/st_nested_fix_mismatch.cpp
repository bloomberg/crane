#include "st_nested_fix_mismatch.h"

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

StNestedFixMismatch::stream StNestedFixMismatch::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename StNestedFixMismatch::stream::SCons {
        return {n, sconst(n)};
      });
}

StNestedFixMismatch::stream StNestedFixMismatch::sfrom(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename StNestedFixMismatch::stream::SCons {
        return {n, sfrom((n + 1))};
      });
}

StNestedFixMismatch::stream
StNestedFixMismatch::smap(const crane::fn<uint64_t(uint64_t)> &f,
                          const StNestedFixMismatch::stream &s) {
  const auto &[a0, a1] =
      std::get<typename StNestedFixMismatch::stream::SCons>(s.v());
  return stream::lazy_(
      [=,
       f = f]() mutable -> typename StNestedFixMismatch::stream::SCons {
        return {f(a0), smap(f, a1)};
      });
}

List<uint64_t>
StNestedFixMismatch::stake(uint64_t k, const StNestedFixMismatch::stream &s) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  StNestedFixMismatch::stream _loop_s = s;
  while (true) {
    if (k <= 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t k_ = k - 1;
    const auto &[a0, a1] =
        std::get<typename StNestedFixMismatch::stream::SCons>(_loop_s.v());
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

uint64_t StNestedFixMismatch::shd(const StNestedFixMismatch::stream &s) {
  const auto &[a0, _] =
      std::get<typename StNestedFixMismatch::stream::SCons>(s.v());
  return a0;
}

StNestedFixMismatch::st<std::monostate> StNestedFixMismatch::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

StNestedFixMismatch::stream
StNestedFixMismatch::stl(const StNestedFixMismatch::stream &s) {
  const auto &[_, a1] =
      std::get<typename StNestedFixMismatch::stream::SCons>(s.v());
  return a1;
}

uint64_t StNestedFixMismatch::mt_obs(const StNestedFixMismatch::mterm &t) {
  // Explicit stack replaces the non-tail recursion of mt_obs: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    const StNestedFixMismatch::mterm *t;
  };

  struct _call_ml_obs_entry {
    const StNestedFixMismatch::mlist *l;
  };

  struct _after_ml_obs_entry_in_MAdd {
    uint64_t _tmp4;
  };

  struct _after_ml_obs_entry_in_MCons {
    uint64_t _tmp2;
  };

  struct _after_mt_obs_in_MAdd {
    const StNestedFixMismatch::mlist *a10;
  };

  struct _after_mt_obs_in_MCons {
    const StNestedFixMismatch::mlist *a1;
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
      const StNestedFixMismatch::mterm &t = *_f.t;
      if (std::holds_alternative<typename StNestedFixMismatch::mterm::MLit>(
              t.v())) {
        const auto &[a00] =
            std::get<typename StNestedFixMismatch::mterm::MLit>(t.v());
        _result = std::move(a00);
      } else {
        const auto &[a00, a10] =
            std::get<typename StNestedFixMismatch::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_mt_obs_in_MAdd{crane_raw(a10)});
        _stack.emplace_back(_call{crane_raw(a00)});
      }
    } else if (std::holds_alternative<_call_ml_obs_entry>(_popped)) {
      auto _f = std::move(std::get<_call_ml_obs_entry>(_popped));
      _stack.pop_back();
      const StNestedFixMismatch::mlist &l = *_f.l;
      if (std::holds_alternative<typename StNestedFixMismatch::mlist::MNil>(
              l.v())) {
        _result = 1;
      } else {
        const auto &[a0, a1] =
            std::get<typename StNestedFixMismatch::mlist::MCons>(l.v());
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
      const StNestedFixMismatch::mlist &a10 = *_f.a10;
      _stack.emplace_back(_after_ml_obs_entry_in_MAdd{_result});
      _stack.emplace_back(_call_ml_obs_entry{&a10});
    } else {
      auto _f = std::move(std::get<_after_mt_obs_in_MCons>(_popped));
      _stack.pop_back();
      const StNestedFixMismatch::mlist &a1 = *_f.a1;
      _stack.emplace_back(_after_ml_obs_entry_in_MCons{_result});
      _stack.emplace_back(_call_ml_obs_entry{&a1});
    }
  }
  return _result;
}

uint64_t StNestedFixMismatch::ml_obs(const StNestedFixMismatch::mlist &l) {
  // Explicit stack replaces the non-tail recursion of ml_obs: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    const StNestedFixMismatch::mlist *l;
  };

  struct _call_mt_obs_entry {
    const StNestedFixMismatch::mterm *t;
  };

  struct _after_ml_obs_in_MAdd {
    uint64_t _tmp2;
  };

  struct _after_ml_obs_in_MCons {
    uint64_t _tmp4;
  };

  struct _after_mt_obs_entry_in_MAdd {
    const StNestedFixMismatch::mlist *a1;
  };

  struct _after_mt_obs_entry_in_MCons {
    const StNestedFixMismatch::mlist *a10;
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
      const StNestedFixMismatch::mlist &l = *_f.l;
      if (std::holds_alternative<typename StNestedFixMismatch::mlist::MNil>(
              l.v())) {
        _result = 1;
      } else {
        const auto &[a00, a10] =
            std::get<typename StNestedFixMismatch::mlist::MCons>(l.v());
        _stack.emplace_back(_after_mt_obs_entry_in_MCons{crane_raw(a10)});
        _stack.emplace_back(_call_mt_obs_entry{crane_raw(a00)});
      }
    } else if (std::holds_alternative<_call_mt_obs_entry>(_popped)) {
      auto _f = std::move(std::get<_call_mt_obs_entry>(_popped));
      _stack.pop_back();
      const StNestedFixMismatch::mterm &t = *_f.t;
      if (std::holds_alternative<typename StNestedFixMismatch::mterm::MLit>(
              t.v())) {
        const auto &[a0] =
            std::get<typename StNestedFixMismatch::mterm::MLit>(t.v());
        _result = std::move(a0);
      } else {
        const auto &[a0, a1] =
            std::get<typename StNestedFixMismatch::mterm::MAdd>(t.v());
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
      const StNestedFixMismatch::mlist &a1 = *_f.a1;
      _stack.emplace_back(_after_ml_obs_in_MAdd{_result});
      _stack.emplace_back(_call{&a1});
    } else {
      auto _f = std::move(std::get<_after_mt_obs_entry_in_MCons>(_popped));
      _stack.pop_back();
      const StNestedFixMismatch::mlist &a10 = *_f.a10;
      _stack.emplace_back(_after_ml_obs_in_MCons{_result});
      _stack.emplace_back(_call{&a10});
    }
  }
  return _result;
}

uint64_t StNestedFixMismatch::r7_obs(const StNestedFixMismatch::big7 &r) {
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

uint64_t StNestedFixMismatch::g1(const uint64_t *, std::span<uint64_t> q,
                                 uint64_t acc, uint64_t) {
  auto _once1 = std::sub_sat(UINT64_C(6), acc) + std::sub_sat(UINT64_C(9), acc);
  uint64_t x1 = _once1 % UINT64_C(1000);
  auto _once2 = 3 * x1;
  auto _once3 = _once2 % UINT64_C(97);
  auto _once4 = std::sub_sat(x1, UINT64_C(4));
  auto _once5 = _once4 % UINT64_C(3);
  auto _once6 = _once3 % UINT64_C(3);
  std::swap(q[_once5], q[_once6]);
  auto _once7 = 5 + x1;
  auto _once8 = _once7 % UINT64_C(1000) * acc;
  return _once8 % UINT64_C(97);
}

uint64_t StNestedFixMismatch::st_2() {
  std::shared_ptr<uint64_t> r0 = std::make_shared<uint64_t>(UINT64_C(9));
  std::shared_ptr<std::vector<uint64_t>> a0 =
      crane::st::make_filled<std::shared_ptr<std::vector<uint64_t>>>(
          3uz, UINT64_C(8));
  auto h25 = [&](uint64_t k26, uint64_t acc27) -> uint64_t {
    // Explicit stack replaces the non-tail recursion of h25: _call frames are
    // pending calls, _after frames resume a caller.
    struct _call {
      uint64_t acc27;
      uint64_t k26;
    };

    struct _after_h25_in_S {};

    using _frame = std::variant<_call, _after_h25_in_S>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{acc27, k26});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        uint64_t acc27 = _f.acc27;
        uint64_t k26 = _f.k26;
        if (k26 <= 0) {
          _result = 0;
        } else {
          uint64_t km29 = k26 - 1;
          *r0.get() = km29;
          _stack.emplace_back(_after_h25_in_S{});
          _stack.emplace_back(_call{km29, km29});
        }
      } else {
        auto _f = std::move(std::get<_after_h25_in_S>(_popped));
        _stack.pop_back();
        uint64_t w31 = _result;
        *r0.get() = w31;
        auto _once1 = UINT64_C(20);
        auto _once2 = w31 + _once1 % UINT64_C(97);
        _result = _once2 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y32 = h25(UINT64_C(4), UINT64_C(1));
  auto h33 = [&](uint64_t k34) -> uint64_t {
    // Explicit stack replaces the non-tail recursion of h33: _call frames are
    // pending calls, _after frames resume a caller.
    struct _call {
      uint64_t acc35;
      uint64_t k34;
    };

    struct _after_h33_in_S {
      uint64_t km37;
    };

    using _frame = std::variant<_call, _after_h33_in_S>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{y32, k34});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        uint64_t y32 = _f.acc35;
        uint64_t k34 = _f.k34;
        if (k34 <= 0) {
          auto _once3 = 2 + y32;
          _result = _once3 % UINT64_C(1000);
        } else {
          uint64_t km37 = k34 - 1;
          auto _once4 = y32 * 1;
          auto _once5 = _once4 % UINT64_C(97);
          auto _once6 = std::min(UINT64_C(7), y32);
          auto _once7 = _once6 % UINT64_C(3);
          auto _once8 = _once5 % UINT64_C(3);
          std::swap((*a0)[_once7], (*a0)[_once8]);
          uint64_t z38 = [&]() -> uint64_t {
            if (UINT64_C(1) < UINT64_C(5)) {
              auto h39 = [&](uint64_t k40, uint64_t,
                             const std::shared_ptr<uint64_t> &) -> uint64_t {
                // Loop replaces the tail recursion: each recursive call updates
                // the loop variables.
                while (true) {
                  if (k40 <= 0) {
                    auto _once9 = km37 * km37;
                    return _once9 % UINT64_C(97);
                  }
                  uint64_t km43 = k40 - 1;
                  k40 = km43;
                }
              };
              uint64_t y45 =
                  h39(UINT64_C(2), std::sub_sat(y32, UINT64_C(3)), r0);
              auto _once10 = y32 + y45;
              h39(UINT64_C(5), _once10 % UINT64_C(1000), r0);
              *r0.get() = y32;
              auto _once11 = 3 * km37;
              uint64_t _x1 = ST::template for_each_with<uint64_t, uint64_t>(
                  ListDef::seq(UINT64_C(0), UINT64_C(0)),
                  _once11 % UINT64_C(97), [=](uint64_t _x0,
                                              uint64_t _x1) -> uint64_t {
                                            return g1(r0.get(), *a0, _x0, _x1);
                                          });
              uint64_t x48 = *r0.get();
              auto h49 = [&](uint64_t k50, uint64_t _x2,
                             uint64_t *p52_view) -> uint64_t {
                // Explicit stack replaces the non-tail recursion of h49: _call
                // frames are pending calls, _after frames resume a caller.
                struct _call {
                  uint64_t _x2;
                  uint64_t k50;
                };

                struct _after_h49_in_S {};

                using _frame = std::variant<_call, _after_h49_in_S>;
                uint64_t _result{};
                crane::small_vector<_frame> _stack;
                _stack.emplace_back(_call{_x2, k50});
                while (!_stack.empty()) {
                  _frame &_popped = _stack.back();
                  if (std::holds_alternative<_call>(_popped)) {
                    auto _f = std::move(std::get<_call>(_popped));
                    _stack.pop_back();
                    uint64_t _x2 = _f._x2;
                    uint64_t k50 = _f.k50;
                    if (k50 <= 0) {
                      auto _once12 = UINT64_C(15);
                      _result = _once12 % UINT64_C(1000);
                    } else {
                      uint64_t km53 = k50 - 1;
                      _stack.emplace_back(_after_h49_in_S{});
                      auto _once16 = y45 + x48;
                      _stack.emplace_back(_call{std::sub_sat<uint64_t>(
                          UINT64_C(0), _once16 % UINT64_C(1000)),
                                                km53});
                    }
                  } else {
                    auto _f = std::move(std::get<_after_h49_in_S>(_popped));
                    _stack.pop_back();
                    uint64_t w56 = _result;
                    *p52_view = w56;
                    auto _once17 = w56 + std::sub_sat(x48, UINT64_C(1));
                    _result = _once17 % UINT64_C(1000);
                  }
                }
                return _result;
              };
              return h49(UINT64_C(2), std::min(y32, UINT64_C(0)), r0.get());
            }
            if (y32 < (km37 + 6) % 1000) {
              auto _once18 = 6 + km37;
              uint64_t y57 = ST::template for_each_with<uint64_t, uint64_t>(
                  ListDef::seq(UINT64_C(0), UINT64_C(2)),
                  _once18 % UINT64_C(1000),
                  [=](uint64_t _x0,
                      uint64_t _x1) -> uint64_t {
                    return g1(r0.get(), *a0, _x0, _x1);
                  });
              auto h58 = [&](uint64_t k59, uint64_t acc60,
                             const std::shared_ptr<uint64_t> &) -> uint64_t {
                // Loop replaces the tail recursion: each recursive call updates
                // the loop variables.
                while (true) {
                  if (k59 <= 0) {
                    auto _once19 = y32 + y57;
                    return _once19 % UINT64_C(1000);
                  } else {
                    uint64_t km62 = k59 - 1;
                    uint64_t _x0 = g1(r0.get(), *a0, std::min(y57, y32),
                                      std::sub_sat(y32, UINT64_C(2)));
                    auto _once20 =
                        std::sub_sat(km37, UINT64_C(1)) * std::min(acc60, y57);
                    *r0.get() = (_once20 % UINT64_C(97));
                    acc60 = 0;
                    k59 = km62;
                  }
                }
              };
              return h58(UINT64_C(5), std::sub_sat(UINT64_C(0), y57), r0);
            }
            auto _once21 = y32 + km37;
            uint64_t y64 = ST::template for_each_with<uint64_t, uint64_t>(
                ListDef::seq(UINT64_C(0), UINT64_C(1)),
                _once21 % UINT64_C(1000), [=](uint64_t _x0,
                                              uint64_t _x1) -> uint64_t {
                                            return g1(r0.get(), *a0, _x0, _x1);
                                          });
            auto h65 = [&](uint64_t k66, uint64_t,
                           std::span<uint64_t> q68_view) -> uint64_t {
              // Loop replaces the tail recursion: each recursive call updates
              // the loop variables.
              while (true) {
                if (k66 <= 0) {
                  auto _once22 = y64 + y64;
                  return _once22 % UINT64_C(1000);
                }
                uint64_t km69 = k66 - 1;
                auto _once23 = UINT64_C(21);
                auto _once24 = y64 + _once23 % UINT64_C(97);
                auto _once25 = km69 % 3;
                auto _once26 = _once24 % UINT64_C(1000);
                q68_view[_once25] = _once26;
                k66 = km69;
              }
            };
            uint64_t y71 = h65(UINT64_C(4), UINT64_C(8), *a0);
            *r0.get() = y71;
            auto _once27 =
                std::sub_sat(y32, y32) + std::sub_sat(UINT64_C(3), y71);
            return _once27 % UINT64_C(1000);
          }();
          auto h73 = [&](uint64_t k74, uint64_t acc75,
                         const std::shared_ptr<uint64_t> &) -> uint64_t {
            // Loop replaces the tail recursion: each recursive call updates the
            // loop variables.
            while (true) {
              if (k74 <= 0) {
                return 0;
              }
              uint64_t km77 = k74 - 1;
              auto _once28 = 0 * z38;
              auto _once29 = z38 + acc75;
              uint64_t x78 = std::sub_sat<uint64_t>(_once29 % UINT64_C(1000),
                                                    _once28 % UINT64_C(97));
              acc75 = x78;
              k74 = km77;
            }
          };
          auto _once30 = y32 + y32;
          uint64_t _x0 = h73(UINT64_C(3), _once30 % UINT64_C(1000), r0);
          _stack.emplace_back(_after_h33_in_S{km37});
          _stack.emplace_back(_call{z38, km37});
        }
      } else {
        auto _f = std::move(std::get<_after_h33_in_S>(_popped));
        _stack.pop_back();
        uint64_t km37 = _f.km37;
        uint64_t w80 = std::move(_result);
        auto _once31 = w80 + km37;
        _result = _once31 % UINT64_C(1000);
      }
    }
    return _result;
  };
  uint64_t y81 = h33(UINT64_C(2));
  uint64_t _x = [&]() -> uint64_t {
    if (std::sub_sat(y32, UINT64_C(6)) < std::sub_sat(UINT64_C(2), y81)) {
      uint64_t x83 = *r0.get();
      uint64_t x84 = *r0.get();
      *r0.get() = UINT64_C(0);
      auto _once32 = x84 + x84;
      *r0.get() = (_once32 % UINT64_C(1000));
      uint64_t x85 = *r0.get();
      uint64_t x86 = *r0.get();
      auto _once33 = x83 + 8;
      *r0.get() = (_once33 % UINT64_C(1000));
      auto _once34 = x85 + x86;
      *r0.get() = (_once34 % UINT64_C(1000));
      auto _once35 = x84 * x84;
      auto _once36 = _once35 % UINT64_C(97) + UINT64_C(0);
      return _once36 % UINT64_C(1000);
    }
    auto h87 =
        [&](uint64_t k88, uint64_t acc89, uint64_t *p90_view) -> uint64_t {
          // Explicit stack replaces the non-tail recursion of h87: _call frames
          // are pending calls, _after frames resume a caller.
          struct _call {
            uint64_t acc89;
            uint64_t k88;
          };

          struct _after_h87_in_S {
            uint64_t x93;
          };

          using _frame = std::variant<_call, _after_h87_in_S>;
          uint64_t _result{};
          crane::small_vector<_frame> _stack;
          _stack.emplace_back(_call{acc89, k88});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              auto _f = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              uint64_t acc89 = _f.acc89;
              uint64_t k88 = _f.k88;
              if (k88 <= 0) {
                auto _once37 = acc89 * y81;
                _result = _once37 % UINT64_C(97);
              } else {
                uint64_t km91 = k88 - 1;
                uint64_t r92 = km91;
                uint64_t x93 = *p90_view;
                uint64_t x94 = r92;
                auto _once38 = x94 + km91;
                *p90_view = (_once38 % UINT64_C(1000));
                auto _once39 = x94 + x93;
                r92 = (_once39 % UINT64_C(1000));
                _stack.emplace_back(_after_h87_in_S{x93});
                auto _once40 = 1 * y81;
                auto _once41 = _once40 % UINT64_C(97) + x94;
                _stack.emplace_back(_call{_once41 % UINT64_C(1000), km91});
              }
            } else {
              auto _f = std::move(std::get<_after_h87_in_S>(_popped));
              _stack.pop_back();
              uint64_t x93 = _f.x93;
              uint64_t w95 = _result;
              auto _once42 = w95 + x93;
              _result = _once42 % UINT64_C(1000);
            }
          }
          return _result;
        };
    auto _once43 = 5 + y81;
    uint64_t y96 = h87(UINT64_C(3), _once43 % UINT64_C(1000), r0.get());
    auto _once44 = UINT64_C(8);
    uint64_t y97 = h87(UINT64_C(0), _once44 % UINT64_C(1000), r0.get());
    auto h98 =
        [&](uint64_t k99, uint64_t acc100,
            const std::shared_ptr<uint64_t> &p101,
            const std::shared_ptr<std::vector<uint64_t>> &q102) -> uint64_t {
          // Loop replaces the tail recursion: each recursive call updates the
          // loop variables.
          while (true) {
            if (k99 <= 0) {
              auto _once45 = y32 * 6;
              return _once45 % UINT64_C(97);
            } else {
              uint64_t km103 = k99 - 1;
              auto h104 =
                  [&](uint64_t k105, uint64_t acc106, uint64_t *p107_view,
                      const std::shared_ptr<std::vector<uint64_t>> &)
                      -> uint64_t {
                    // Explicit stack replaces the non-tail recursion of h104:
                    // _call frames are pending calls, _after frames resume a
                    // caller.
                    struct _call {
                      uint64_t acc106;
                      uint64_t k105;
                    };

                    struct _after_h104_in_S {};

                    using _frame = std::variant<_call, _after_h104_in_S>;
                    uint64_t _result{};
                    crane::small_vector<_frame> _stack;
                    _stack.emplace_back(_call{acc106, k105});
                    while (!_stack.empty()) {
                      _frame &_popped = _stack.back();
                      if (std::holds_alternative<_call>(_popped)) {
                        auto _f = std::move(std::get<_call>(_popped));
                        _stack.pop_back();
                        uint64_t acc106 = _f.acc106;
                        uint64_t k105 = _f.k105;
                        if (k105 <= 0) {
                          _result = km103;
                        } else {
                          uint64_t km109 = k105 - 1;
                          auto _once46 = y97 + acc106;
                          auto _once47 = acc100 + _once46 % UINT64_C(1000);
                          *p107_view = (_once47 % UINT64_C(1000));
                          _stack.emplace_back(_after_h104_in_S{});
                          auto _once48 = UINT64_C(24);
                          _stack.emplace_back(
                              _call{_once48 % UINT64_C(97), km109});
                        }
                      } else {
                        auto _f =
                            std::move(std::get<_after_h104_in_S>(_popped));
                        _stack.pop_back();
                        uint64_t w110 = _result;
                        *p107_view = w110;
                        auto _once49 = w110 + std::sub_sat(acc100, UINT64_C(7));
                        _result = _once49 % UINT64_C(1000);
                      }
                    }
                    return _result;
                  };
              uint64_t _x = h104(UINT64_C(5), y96, p101.get(), q102);
              auto _once50 = UINT64_C(7);
              uint64_t _x0 =
                  h104(UINT64_C(5), _once50 % UINT64_C(1000), r0.get(), q102);
              uint64_t _x1 = *r0.get();
              uint64_t x114 = *r0.get();
              *r0.get() = UINT64_C(7);
              auto _once51 = x114 + x114;
              *r0.get() = (_once51 % UINT64_C(1000));
              auto _once52 = UINT64_C(56);
              auto _once53 = _once52 % UINT64_C(97);
              auto _once54 = std::sub_sat(UINT64_C(8), y32);
              auto _once55 = _once54 % UINT64_C(3);
              auto _once56 = _once53 % UINT64_C(3);
              std::swap((*q102)[_once55], (*q102)[_once56]);
              auto _once57 = km103 + std::sub_sat(y81, y96);
              acc100 = _once57 % UINT64_C(1000);
              k99 = km103;
            }
          }
        };
    uint64_t y115 = h98(UINT64_C(5), y81, r0, a0);
    auto _once58 = 3 * y115;
    return std::sub_sat<uint64_t>(_once58 % UINT64_C(97), UINT64_C(8));
  }();
  return y81;
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (true) {
    if (len <= 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t len0 = len - 1;
    auto _cell = typename List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node = (
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell)));
    _write = &std::get<typename List<uint64_t>::Cons>(_node.v_mut()).l;
    len = len0;
    start = (start + 1);
    continue;
  }
  return std::move(*_root);
}
