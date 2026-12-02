#include "imp_while.h"

uint64_t eval(std::span<const uint64_t> vars, const Expr &e) {
  if (std::holds_alternative<Expr::Num>(e.v())) {
    const auto &[n] = std::get<Expr::Num>(e.v());
    return n;
  } else if (std::holds_alternative<Expr::Var>(e.v())) {
    const auto &[x] = std::get<Expr::Var>(e.v());
    return vars[x];
  } else if (std::holds_alternative<Expr::Add>(e.v())) {
    const auto &[a, b] = std::get<Expr::Add>(e.v());
    uint64_t x = eval(vars, *a);
    uint64_t y = eval(vars, *b);
    return x + y;
  } else if (std::holds_alternative<Expr::Sub>(e.v())) {
    const auto &[a, b] = std::get<Expr::Sub>(e.v());
    uint64_t x = eval(vars, *a);
    uint64_t y = eval(vars, *b);
    return std::sub_sat(x, y);
  } else if (std::holds_alternative<Expr::Mul>(e.v())) {
    const auto &[a, b] = std::get<Expr::Mul>(e.v());
    uint64_t x = eval(vars, *a);
    uint64_t y = eval(vars, *b);
    return x * y;
  } else {
    const auto &[a, b] = std::get<Expr::Lt>(e.v());
    uint64_t x = eval(vars, *a);
    uint64_t y = eval(vars, *b);
    return x < y ? UINT64_C(1) : UINT64_C(0);
  }
}

uint64_t exec_body(std::span<uint64_t> vars, const Stmt &s) {
  if (std::holds_alternative<Stmt::Skip>(s.v())) {
    return 1;
  } else if (std::holds_alternative<Stmt::Assign>(s.v())) {
    const auto &[x, e] = std::get<Stmt::Assign>(s.v());
    uint64_t v = eval(std::span<const uint64_t>{vars}, e);
    vars[x] = v;
    return 1;
  } else if (std::holds_alternative<Stmt::Seq>(s.v())) {
    const auto &[s1, s2] = std::get<Stmt::Seq>(s.v());
    uint64_t n1 = crane::rec_call<Stmt, uint64_t>(*s1);
    uint64_t n2 = crane::rec_call<Stmt, uint64_t>(*s2);
    return n1 + n2;
  } else if (std::holds_alternative<Stmt::If>(s.v())) {
    const auto &[c, s1, s2] = std::get<Stmt::If>(s.v());
    uint64_t v = eval(std::span<const uint64_t>{vars}, c);
    uint64_t n = v == 0 ? crane::rec_call<Stmt, uint64_t>(*s2)
                        : crane::rec_call<Stmt, uint64_t>(*s1);
    return n + 1;
  } else {
    const auto &[c, body] = std::get<Stmt::While>(s.v());
    uint64_t v = eval(std::span<const uint64_t>{vars}, c);
    if (v == 0) {
      return 1;
    } else {
      uint64_t n1 = crane::rec_call<Stmt, uint64_t>(*body);
      uint64_t n2 = crane::rec_call<Stmt, uint64_t>(
          Stmt::While_(c, crane::shared_child(body)));
      return n1 + n2 + 1;
    }
  }
}

uint64_t exec(const std::shared_ptr<std::vector<uint64_t>> &vars,
              const Stmt &s) {
  return crane::rec<Stmt, uint64_t>(
      [=](Stmt _x0) -> uint64_t { return exec_body(*vars, _x0); },
      s);
}

std::pair<uint64_t, List<uint64_t>> run(uint64_t n, const Stmt &s) {
  std::shared_ptr<std::vector<uint64_t>> vars =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(0));
  uint64_t steps = exec(vars, s);
  return std::make_pair(steps, ST::array_to_list<uint64_t>(*vars));
}

Stmt factorial(uint64_t k) {
  return Stmt::seq(Stmt::assign(UINT64_C(0), Expr::num(k)),
                   Stmt::seq(Stmt::assign(UINT64_C(1), Expr::num(UINT64_C(1))),
                             Stmt::While_(
                                 Expr::lt(Expr::num(UINT64_C(0)),
                                          Expr::var(UINT64_C(0))),
                                 Stmt::seq(
                                     Stmt::assign(
                                         UINT64_C(1),
                                         Expr::mul(Expr::var(UINT64_C(1)),
                                                   Expr::var(UINT64_C(0)))),
                                     Stmt::assign(
                                         UINT64_C(0),
                                         Expr::sub(Expr::var(UINT64_C(0)),
                                                   Expr::num(UINT64_C(1))))))));
}

Stmt fibonacci(uint64_t k) {
  return Stmt::seq(
      Stmt::assign(UINT64_C(0), Expr::num(k)),
      Stmt::seq(
          Stmt::assign(UINT64_C(1), Expr::num(UINT64_C(0))),
          Stmt::seq(Stmt::assign(UINT64_C(2), Expr::num(UINT64_C(1))),
                    Stmt::While_(
                        Expr::lt(Expr::num(UINT64_C(0)),
                                 Expr::var(UINT64_C(0))),
                        Stmt::seq(
                            Stmt::assign(UINT64_C(3),
                                         Expr::add(Expr::var(UINT64_C(1)),
                                                   Expr::var(UINT64_C(2)))),
                            Stmt::seq(
                                Stmt::assign(UINT64_C(1),
                                             Expr::var(UINT64_C(2))),
                                Stmt::seq(
                                    Stmt::assign(UINT64_C(2),
                                                 Expr::var(UINT64_C(3))),
                                    Stmt::assign(
                                        UINT64_C(0),
                                        Expr::sub(Expr::var(UINT64_C(0)),
                                                  Expr::num(UINT64_C(1)))))))))));
}

Stmt square(uint64_t k) {
  return Stmt::seq(
      Stmt::assign(UINT64_C(0), Expr::num(k)),
      Stmt::While_(
          Expr::lt(Expr::num(UINT64_C(0)), Expr::var(UINT64_C(0))),
          Stmt::seq(
              Stmt::assign(UINT64_C(1), Expr::num(k)),
              Stmt::seq(
                  Stmt::While_(
                      Expr::lt(Expr::num(UINT64_C(0)), Expr::var(UINT64_C(1))),
                      Stmt::seq(
                          Stmt::assign(UINT64_C(2),
                                       Expr::add(Expr::var(UINT64_C(2)),
                                                 Expr::num(UINT64_C(1)))),
                          Stmt::assign(UINT64_C(1),
                                       Expr::sub(Expr::var(UINT64_C(1)),
                                                 Expr::num(UINT64_C(1)))))),
                  Stmt::assign(UINT64_C(0), Expr::sub(Expr::var(UINT64_C(0)),
                                                      Expr::num(UINT64_C(1))))))));
}

std::pair<uint64_t, List<uint64_t>> ImpWhile::run_factorial(uint64_t k) {
  return run(2, factorial(k));
}

std::pair<uint64_t, List<uint64_t>> ImpWhile::run_fibonacci(uint64_t k) {
  return run(4, fibonacci(k));
}

std::pair<uint64_t, List<uint64_t>> ImpWhile::run_square(uint64_t k) {
  return run(3, square(k));
}

uint64_t ImpWhile::nth(uint64_t n, const List<uint64_t> &l, uint64_t default_) {
  if (n == 0) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
      return x;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<List<uint64_t>::Cons>(l.v());
      return nth(m, *l_, default_);
    }
  }
}
