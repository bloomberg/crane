#include "reduced_call_matched_constructor.h"

Positive Coq_Pos::succ(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return Positive::xo(succ(*p));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xi(crane::shared_child(p));
  } else {
    return Positive::xo(Positive::xh());
  }
}

Positive Coq_Pos::add(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(add(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(add(*p, *q));
    } else {
      return Positive::xi(crane::shared_child(p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(succ(*q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(crane::shared_child(q));
    } else {
      return Positive::xo(Positive::xh());
    }
  }
}

Positive Coq_Pos::add_carry(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else {
      return Positive::xi(succ(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(succ(*q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(succ(*q));
    } else {
      return Positive::xi(Positive::xh());
    }
  }
}

Positive Coq_Pos::mul(const Positive &x, Positive y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return add(y, Positive::xo(mul(*p, y)));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xo(mul(*p, std::move(y)));
  } else {
    return y;
  }
}

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      1);
}

N BinNat::add(const N &n, const N &m) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return m;
  }
  const auto &[p] = std::get<N::Npos>(n.v());
  if (std::holds_alternative<N::N0>(m.v())) {
    return n;
  }
  const auto &[q] = std::get<N::Npos>(m.v());
  return N::npos(Coq_Pos::add(p, q));
}

N BinNat::mul(const N &n, const N &m) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return N::n0();
  }
  const auto &[p] = std::get<N::Npos>(n.v());
  if (std::holds_alternative<N::N0>(m.v())) {
    return N::n0();
  }
  const auto &[q] = std::get<N::Npos>(m.v());
  return N::npos(Coq_Pos::mul(p, q));
}

uint64_t BinNat::to_nat(const N &a) {
  if (std::holds_alternative<N::N0>(a.v())) {
    return 0;
  }
  const auto &[p] = std::get<N::Npos>(a.v());
  return Pos::to_nat(p);
}

uint64_t ReducedCallMatchedConstructor::score(const String &s) {
  return s.length() * UINT64_C(13) + [&]() -> uint64_t {
    auto _cs = s.get(0);
    if (_cs.has_value()) {
      const Ascii &c = *_cs;
      return Ascii0::nat_of_ascii(c);
    }
    return 0;
  }();
}

N Ascii0::N_of_digits(const List<bool> &l) {
  if (std::holds_alternative<List<bool>::Nil>(l.v())) {
    return N::n0();
  }
  const auto &[b, l_] = std::get<List<bool>::Cons>(l.v());
  return BinNat::add(
      b ? N::npos(Positive::xh()) : N::n0(),
      BinNat::mul(N::npos(Positive::xo(Positive::xh())), N_of_digits(*l_)));
}

N Ascii0::N_of_ascii(const Ascii &a) {
  const auto &[a0, a1, a2, a3, a4, a5, a6, a7] = a;
  return N_of_digits(List<bool>::cons(
      a0,
      List<bool>::cons(
          a1,
          List<bool>::cons(
              a2,
              List<bool>::cons(
                  a3, List<bool>::cons(
                          a4, List<bool>::cons(
                                  a5, List<bool>::cons(
                                          a6, List<bool>::cons(
                                                  a7,
                                                  List<bool>::nil())))))))));
}

uint64_t Ascii0::nat_of_ascii(const Ascii &a) {
  return BinNat::to_nat(N_of_ascii(a));
}
