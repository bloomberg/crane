#include "monadic.h"

std::optional<uint64_t> Monadic::safe_div(uint64_t n, uint64_t m) {
  if (m == 0) {
    return std::optional<uint64_t>();
  }
  uint64_t m_ = m - 1;
  uint64_t S1 = m_ + 1;
  return std::make_optional<uint64_t>(S1 != 0 ? n / S1 : 0);
}

std::optional<uint64_t> Monadic::safe_sub(uint64_t n, uint64_t m) {
  if (n < m) {
    return std::optional<uint64_t>();
  }
  return std::make_optional<uint64_t>(crane::saturating_sub(n, m));
}

std::optional<uint64_t> Monadic::div_then_sub(uint64_t a, uint64_t b,
                                              uint64_t c) {
  return option_bind<uint64_t, uint64_t>(safe_div(a, b), [=](uint64_t x) {
    return option_bind<uint64_t, uint64_t>(safe_sub(x, c),
                                           option_return<uint64_t>);
  });
}

Monadic::State<std::pair<uint64_t, uint64_t>, std::monostate>
Monadic::fib_state(uint64_t n) {
  return ListDef::seq(0, n)
      .template fold_left<
          Monadic::State<std::pair<uint64_t, uint64_t>, std::monostate>>(
          [](crane::fn<std::pair<std::monostate, std::pair<uint64_t, uint64_t>>(
              std::pair<uint64_t, uint64_t>)> acc,
             uint64_t) {
            return state_bind<std::pair<uint64_t, uint64_t>, std::monostate,
                              std::monostate>(
                std::move(acc), [](std::monostate) {
                  return state_bind<std::pair<uint64_t, uint64_t>,
                                    std::pair<uint64_t, uint64_t>,
                                    std::monostate>(
                      state_get<std::pair<uint64_t, uint64_t>>(),
                      [](std::pair<uint64_t, uint64_t> pat) {
                        const auto &[a, b] = pat;
                        return state_put<std::pair<uint64_t, uint64_t>>(
                            std::make_pair(b, a + b));
                      });
                });
          },
          state_return<std::pair<uint64_t, uint64_t>, std::monostate>(
              std::monostate{}));
}

uint64_t Monadic::fib(uint64_t n) {
  if (n <= 2) {
    return n;
  }
  auto [_, p] = fib_state(n)(std::make_pair(UINT64_C(0), UINT64_C(1)));
  const auto &[a, _] = p;
  return a;
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, seq(start + 1, len0));
}
