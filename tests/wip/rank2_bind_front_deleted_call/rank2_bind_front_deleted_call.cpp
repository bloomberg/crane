#include "rank2_bind_front_deleted_call.h"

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

Rank2BindFrontDeletedCall::stream
Rank2BindFrontDeletedCall::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename Rank2BindFrontDeletedCall::stream::SCons {
        return {n, sconst(n)};
      });
}

Rank2BindFrontDeletedCall::stream Rank2BindFrontDeletedCall::sfrom(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename Rank2BindFrontDeletedCall::stream::SCons {
        return {n, sfrom((n + 1))};
      });
}

Rank2BindFrontDeletedCall::stream
Rank2BindFrontDeletedCall::smap(const crane::fn<uint64_t(uint64_t)> &f,
                                const Rank2BindFrontDeletedCall::stream &s) {
  const auto &[a0, a1] =
      std::get<typename Rank2BindFrontDeletedCall::stream::SCons>(s.v());
  return stream::lazy_(
      [=,
       f = f]() mutable -> typename Rank2BindFrontDeletedCall::stream::SCons {
        return {f(a0), smap(f, a1)};
      });
}

List<uint64_t>
Rank2BindFrontDeletedCall::stake(uint64_t k,
                                 const Rank2BindFrontDeletedCall::stream &s) {
  if (k <= 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[a0, a1] =
      std::get<typename Rank2BindFrontDeletedCall::stream::SCons>(s.v());
  return List<uint64_t>::cons(a0, stake(k_, a1));
}

uint64_t
Rank2BindFrontDeletedCall::shd(const Rank2BindFrontDeletedCall::stream &s) {
  const auto &[a0, _] =
      std::get<typename Rank2BindFrontDeletedCall::stream::SCons>(s.v());
  return a0;
}

Rank2BindFrontDeletedCall::st<std::monostate>
Rank2BindFrontDeletedCall::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

Rank2BindFrontDeletedCall::stream
Rank2BindFrontDeletedCall::stl(const Rank2BindFrontDeletedCall::stream &s) {
  const auto &[_, a1] =
      std::get<typename Rank2BindFrontDeletedCall::stream::SCons>(s.v());
  return a1;
}

uint64_t
Rank2BindFrontDeletedCall::mt_obs(const Rank2BindFrontDeletedCall::mterm &t) {
  if (std::holds_alternative<typename Rank2BindFrontDeletedCall::mterm::MLit>(
          t.v())) {
    const auto &[a0] =
        std::get<typename Rank2BindFrontDeletedCall::mterm::MLit>(t.v());
    return a0;
  } else {
    const auto &[a0, a1] =
        std::get<typename Rank2BindFrontDeletedCall::mterm::MAdd>(t.v());
    auto _once1 = mt_obs(*a0) * 5 + ml_obs(*a1);
    return _once1 % UINT64_C(10007);
  }
}

uint64_t
Rank2BindFrontDeletedCall::ml_obs(const Rank2BindFrontDeletedCall::mlist &l) {
  if (std::holds_alternative<typename Rank2BindFrontDeletedCall::mlist::MNil>(
          l.v())) {
    return 1;
  } else {
    const auto &[a0, a1] =
        std::get<typename Rank2BindFrontDeletedCall::mlist::MCons>(l.v());
    auto _once1 = mt_obs(*a0) * 3 + ml_obs(*a1);
    return _once1 % UINT64_C(10007);
  }
}

uint64_t
Rank2BindFrontDeletedCall::r7_obs(const Rank2BindFrontDeletedCall::big7 &r) {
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

uint64_t Rank2BindFrontDeletedCall::b2n(bool b) {
  if (b) {
    return 1;
  }
  return 0;
}
