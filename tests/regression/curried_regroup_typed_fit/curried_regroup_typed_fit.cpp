#include "curried_regroup_typed_fit.h"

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

CurriedRegroupTypedFit::stream CurriedRegroupTypedFit::sconst(uint64_t n) {
  return stream::lazy_([=]() mutable -> CurriedRegroupTypedFit::stream::SCons {
    return {n, sconst(n)};
  });
}

CurriedRegroupTypedFit::stream CurriedRegroupTypedFit::sfrom(uint64_t n) {
  return stream::lazy_([=]() mutable -> CurriedRegroupTypedFit::stream::SCons {
    return {n, sfrom(n + 1)};
  });
}

CurriedRegroupTypedFit::stream
CurriedRegroupTypedFit::smap(const crane::fn<uint64_t(uint64_t)> &f,
                             const CurriedRegroupTypedFit::stream &s) {
  const auto &[x, r] = std::get<CurriedRegroupTypedFit::stream::SCons>(s.v());
  return stream::lazy_(
      [=, f = f]() mutable -> CurriedRegroupTypedFit::stream::SCons {
        return {f(x), smap(f, r)};
      });
}

List<uint64_t>
CurriedRegroupTypedFit::stake(uint64_t k,
                              const CurriedRegroupTypedFit::stream &s) {
  if (k == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[x, r] = std::get<CurriedRegroupTypedFit::stream::SCons>(s.v());
  return List<uint64_t>::cons(x, stake(k_, r));
}

uint64_t CurriedRegroupTypedFit::shd(const CurriedRegroupTypedFit::stream &s) {
  const auto &[x, _] = std::get<CurriedRegroupTypedFit::stream::SCons>(s.v());
  return x;
}

CurriedRegroupTypedFit::st<std::monostate>
CurriedRegroupTypedFit::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

CurriedRegroupTypedFit::stream
CurriedRegroupTypedFit::stl(const CurriedRegroupTypedFit::stream &s) {
  const auto &[_, r] = std::get<CurriedRegroupTypedFit::stream::SCons>(s.v());
  return r;
}

uint64_t
CurriedRegroupTypedFit::mt_obs(const CurriedRegroupTypedFit::mterm &t) {
  if (std::holds_alternative<CurriedRegroupTypedFit::mterm::MLit>(t.v())) {
    const auto &[n] = std::get<CurriedRegroupTypedFit::mterm::MLit>(t.v());
    return n;
  } else {
    const auto &[a, l] = std::get<CurriedRegroupTypedFit::mterm::MAdd>(t.v());
    return (mt_obs(*a) * 5 + ml_obs(*l)) % 10007;
  }
}

uint64_t
CurriedRegroupTypedFit::ml_obs(const CurriedRegroupTypedFit::mlist &l) {
  if (std::holds_alternative<CurriedRegroupTypedFit::mlist::MNil>(l.v())) {
    return 1;
  }
  const auto &[t, r] = std::get<CurriedRegroupTypedFit::mlist::MCons>(l.v());
  return (mt_obs(*t) * 3 + ml_obs(*r)) % 10007;
}

uint64_t CurriedRegroupTypedFit::r7_obs(const CurriedRegroupTypedFit::big7 &r) {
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
