#pragma once
/// @file
/// Monad morphisms over abbreviations of function types composed over type
/// constructors (see function_type_family_argument). Found by Ephyra
/// (FZ_RANK2). Expected: extracts under `CRANE_CHECK_IR`; `t_1 = 14`,
/// `t_2 = 111`.

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct MorphismAbbreviationCompose {
  template <typename F, typename G> using ntr = crane::fn<G(F)>;

  template <typename F, typename G, typename H, typename X, typename I,
            typename J>
  static crane::rebind_t<H, X> compose_nt(I &&a, J &&b,
                                          crane::rebind_t<F, X> x) {
    return b(std::type_identity<X>{}, a(std::type_identity<X>{}, std::move(x)));
  }

  template <typename A> using rd = crane::fn<A(uint64_t)>;

  template <typename A, typename F>
    requires std::is_invocable_r_v<uint64_t, F &, A>
  static uint64_t ob_rd(F &&f, const std::type_identity_t<rd<A>> &r,
                        uint64_t s) {
    return f(r(s));
  }

  template <typename X>
  static X mr(const std::type_identity_t<rd<X>> &r, uint64_t s) {
    return r(s + 2);
  }

  static inline const uint64_t t_1 = []() {
    return ob_rd<uint64_t>(
        [](uint64_t x) { return x; },
        compose_nt<rd<crane::obj>, rd<crane::obj>, rd<crane::obj>, uint64_t>(
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<rd<X>> x) {
              return [=, x = std::move(x)](uint64_t _x0) -> X {
                return mr<X>(x, _x0);
              };
            },
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<rd<X>> x) {
              return [=, x = std::move(x)](uint64_t _x0) -> X {
                return mr<X>(x, _x0);
              };
            },
            [](uint64_t s) { return s + 8; }),
        2);
  }();
  template <typename A> using sm = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A, typename F>
  static uint64_t ob_sm(F &&f, const std::type_identity_t<sm<A>> &m,
                        uint64_t s) {
    auto [a, s_] = m(s);
    return f(std::move(a)) * 7 + s_;
  }

  template <typename X>
  static std::pair<X, uint64_t> ms(const std::type_identity_t<sm<X>> &m,
                                   uint64_t x) {
    return m(x);
  }

  static inline const uint64_t t_2 = []() {
    return ob_sm<uint64_t>(
        [](uint64_t x) { return x; },
        compose_nt<sm<crane::obj>, sm<crane::obj>, sm<crane::obj>, uint64_t>(
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<sm<X>> x) {
              return [=, x = std::move(x)](uint64_t _x0)
                  -> std::pair<X, uint64_t> { return ms<X>(x, _x0); };
            },
            []<typename X>(std::type_identity<X>,
                           std::type_identity_t<sm<X>> x) {
              return [=, x = std::move(x)](uint64_t _x0)
                  -> std::pair<X, uint64_t> { return ms<X>(x, _x0); };
            },
            [](uint64_t s) { return std::make_pair(s + 9, s); }),
        6);
  }();
};
