#include "curried_read_binder_type.h"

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

CurriedReadBinderType::stream CurriedReadBinderType::sconst(uint64_t n) {
  return stream::lazy_([=]() mutable -> CurriedReadBinderType::stream::SCons {
    return {n, sconst(n)};
  });
}

CurriedReadBinderType::stream CurriedReadBinderType::sfrom(uint64_t n) {
  return stream::lazy_([=]() mutable -> CurriedReadBinderType::stream::SCons {
    return {n, sfrom(n + 1)};
  });
}

CurriedReadBinderType::stream
CurriedReadBinderType::smap(const crane::fn<uint64_t(uint64_t)> &f,
                            const CurriedReadBinderType::stream &s) {
  const auto &[x, r] = std::get<CurriedReadBinderType::stream::SCons>(s.v());
  return stream::lazy_(
      [=, f = f]() mutable -> CurriedReadBinderType::stream::SCons {
        return {f(x), smap(f, r)};
      });
}

List<uint64_t>
CurriedReadBinderType::stake(uint64_t k,
                             const CurriedReadBinderType::stream &s) {
  if (k == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[x, r] = std::get<CurriedReadBinderType::stream::SCons>(s.v());
  return List<uint64_t>::cons(x, stake(k_, r));
}

uint64_t CurriedReadBinderType::shd(const CurriedReadBinderType::stream &s) {
  const auto &[x, _] = std::get<CurriedReadBinderType::stream::SCons>(s.v());
  return x;
}

CurriedReadBinderType::st<std::monostate>
CurriedReadBinderType::sput(uint64_t n) {
  return [=](uint64_t) { return std::make_pair(std::monostate{}, n % 1000); };
}

CurriedReadBinderType::stream
CurriedReadBinderType::stl(const CurriedReadBinderType::stream &s) {
  const auto &[_, r] = std::get<CurriedReadBinderType::stream::SCons>(s.v());
  return r;
}

uint64_t CurriedReadBinderType::mt_obs(const CurriedReadBinderType::mterm &t) {
  if (std::holds_alternative<CurriedReadBinderType::mterm::MLit>(t.v())) {
    const auto &[n] = std::get<CurriedReadBinderType::mterm::MLit>(t.v());
    return n;
  } else {
    const auto &[a, l] = std::get<CurriedReadBinderType::mterm::MAdd>(t.v());
    auto add1 = mt_obs(*a) * 5 + ml_obs(*l);
    return add1 % UINT64_C(10007);
  }
}

uint64_t CurriedReadBinderType::ml_obs(const CurriedReadBinderType::mlist &l) {
  if (std::holds_alternative<CurriedReadBinderType::mlist::MNil>(l.v())) {
    return 1;
  }
  const auto &[t, r] = std::get<CurriedReadBinderType::mlist::MCons>(l.v());
  auto add1 = mt_obs(*t) * 3 + ml_obs(*r);
  return add1 % UINT64_C(10007);
}

uint64_t CurriedReadBinderType::r7_obs(const CurriedReadBinderType::big7 &r) {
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
