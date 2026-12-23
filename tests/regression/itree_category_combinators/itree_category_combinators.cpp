#include "itree_category_combinators.h"

uint64_t ItreeCategoryCombinators::f(uint64_t n) {
  std::cout << "f";
  return n + 1;
}

uint64_t ItreeCategoryCombinators::g(uint64_t n) {
  std::cout << "g";
  return n * 2;
}

uint64_t ItreeCategoryCombinators::h(bool b) {
  std::cout << "g";
  if (b) {
    return 1;
  }
  return 2;
}

Sum<uint64_t, uint64_t>
ItreeCategoryCombinators::step(const Sum<uint64_t, uint64_t> &p) {
  if (std::holds_alternative<Sum<uint64_t, uint64_t>::Inl>(p.v())) {
    const auto &[n] = std::get<Sum<uint64_t, uint64_t>::Inl>(p.v());
    if (n == 0) {
      return Sum<uint64_t, uint64_t>::inr(7);
    }
    uint64_t k = n - 1;
    std::cout << "l";
    return Sum<uint64_t, uint64_t>::inl(k);
  } else {
    const auto &[n] = std::get<Sum<uint64_t, uint64_t>::Inr>(p.v());
    return Sum<uint64_t, uint64_t>::inl(n);
  }
}

uint64_t ItreeCategoryCombinators::t_cat() {
  uint64_t y = f(3);
  return g(y);
}

uint64_t ItreeCategoryCombinators::t_case() { return h(true); }

uint64_t ItreeCategoryCombinators::t_id() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pure_1 = crane::immortal(
      CategoryKleisli::pure<Monad_action<crane::obj>, uint64_t, uint64_t>(
          Datatypes::id<uint64_t>));
  return pure_1(UINT64_C(5))();
}

uint64_t ItreeCategoryCombinators::t_loop() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pure_1 = crane::immortal(CategoryKleisli::pure<
      Monad_action<crane::obj>, uint64_t, Sum<uint64_t, uint64_t>>(
      [](uint64_t x) { return Sum<uint64_t, uint64_t>::inr(x); }));
  static const auto pure_2 = crane::immortal(CategoryKleisli::pure<
      Monad_action<crane::obj>, uint64_t, Sum<uint64_t, uint64_t>>(
      [](uint64_t x0) { return Sum<uint64_t, uint64_t>::inl(x0); }));
  static const auto pure_3 = crane::immortal(
      CategoryKleisli::pure<Monad_action<crane::obj>, Sum<uint64_t, uint64_t>,
                            Sum<Sum<uint64_t, uint64_t>, uint64_t>>(
          [](const Sum<uint64_t, uint64_t> &x0) {
            return Sum<Sum<uint64_t, uint64_t>, uint64_t>::inl(x0);
          }));
  static const auto pure_4 = crane::immortal(
      CategoryKleisli::pure<Monad_action<crane::obj>, uint64_t, uint64_t>(
          Datatypes::id<uint64_t>));
  static const auto pure_5 = crane::immortal(
      CategoryKleisli::pure<Monad_action<crane::obj>, uint64_t,
                            Sum<Sum<uint64_t, uint64_t>, uint64_t>>(
          [](uint64_t x0) {
            return Sum<Sum<uint64_t, uint64_t>, uint64_t>::inr(x0);
          }));
  Sum<uint64_t, uint64_t> y = pure_1(UINT64_C(3))();
  return itree_iter(
      [=](const Sum<uint64_t, uint64_t> &x) {
        Sum<uint64_t, uint64_t> y0 = step(x);
        if (std::holds_alternative<Sum<uint64_t, uint64_t>::Inl>(y0.v())) {
          const auto &[a] = std::get<Sum<uint64_t, uint64_t>::Inl>(y0.v());
          Sum<uint64_t, uint64_t> y1 = pure_2(std::move(a))();
          return pure_3(std::move(y1))();
        } else {
          const auto &[b] = std::get<Sum<uint64_t, uint64_t>::Inr>(y0.v());
          uint64_t y1 = pure_4(std::move(b))();
          return pure_5(y1)();
        }
      },
      y);
}
