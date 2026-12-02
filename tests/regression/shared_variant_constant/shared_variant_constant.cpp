#include "shared_variant_constant.h"

Positive Pos::succ(const Positive &x) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_2 = crane::immortal(Positive::xo(Positive::xh()));
  if (crane::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = crane::get<Positive::XI>(x.v());
    return Positive::xo(succ(*p));
  } else if (crane::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = crane::get<Positive::XO>(x.v());
    return Positive::xi(*p);
  } else {
    return pos_2;
  }
}

Positive Pos::add(const Positive &x, const Positive &y) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_2 = crane::immortal(Positive::xo(Positive::xh()));
  if (crane::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = crane::get<Positive::XI>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else if (crane::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = crane::get<Positive::XO>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return Positive::xi(add(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return Positive::xo(add(*p, *q));
    } else {
      return Positive::xi(*p);
    }
  } else {
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return Positive::xo(succ(*q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return Positive::xi(*q);
    } else {
      return pos_2;
    }
  }
}

Positive Pos::add_carry(const Positive &x, const Positive &y) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_3 = crane::immortal(Positive::xi(Positive::xh()));
  if (crane::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = crane::get<Positive::XI>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return Positive::xi(add_carry(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else {
      return Positive::xi(succ(*p));
    }
  } else if (crane::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = crane::get<Positive::XO>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else {
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return Positive::xi(succ(*q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return Positive::xo(succ(*q));
    } else {
      return pos_3;
    }
  }
}

Positive SharedVariantConstant::seven() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_7 =
      crane::immortal(Positive::xi(Positive::xi(Positive::xh())));
  return pos_7;
}

std::pair<Positive, Positive> SharedVariantConstant::pair_of() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_12 =
      crane::immortal(Positive::xo(Positive::xo(Positive::xi(Positive::xh()))));
  static const auto pos_6 =
      crane::immortal(Positive::xo(Positive::xi(Positive::xh())));
  return std::make_pair(pos_6, pos_12);
}

Positive SharedVariantConstant::add_ten(const Positive &p) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos_10 =
      crane::immortal(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))));
  return Pos::add(p, pos_10);
}

Positive SharedVariantConstant::sum_tens(uint64_t n, Positive acc) {
  if (n == 0) {
    return acc;
  }
  uint64_t m = n - 1;
  return sum_tens(m, add_ten(acc));
}

Positive SharedVariantConstant::huge() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pos = []() {
    auto _lit0 =
        Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xh()))))))))))))))))))))))))))))));
    auto _lit1 =
        Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(std::move(_lit0)))))))))))))))))))))))))))))));
    auto _lit2 =
        Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(std::move(_lit1)))))))))))))))))))))))))))))));
    return crane::immortal(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(Positive::xo(std::move(_lit2))))))))))))))))))))));
  }();
  return pos;
}

std::pair<List<Positive>, List<Positive>>
SharedVariantConstant::with_k(const List<Positive> &k) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k_1 = crane::immortal(List<Positive>::cons(
      Positive::xi(Positive::xh()),
      List<Positive>::cons(Positive::xi(Positive::xo(Positive::xh())),
                           List<Positive>::nil())));
  return std::make_pair(k, k_1);
}
