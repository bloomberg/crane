#pragma once
/// @file
/// Regression (found by qedb's verified SQL parser, Parser/Symbols.v's
/// `uncurry_res`). `curried n R` is a type-level fixpoint, so it is a
/// `crane::obj`. At `n = 0` `uncurry_res` returns its `curried 0 (res nat R)`
/// argument as a `res nat R`. The box may hold the value at its own
/// instantiation (`curried_map`'s `ROk` at `res<uint64_t, uint64_t>`) or at the
/// erased one (an action's `ROk` built under `curried`'s type,
/// `res<crane::obj, crane::obj>`); it used to be any_cast to
/// `res<crane::obj, crane::obj>` only, which threw std::bad_any_cast on the
/// first. It is now read with `crane_any_cast<res<uint64_t, R>>`, which accepts
/// either. Expected: `test` is 9, `test_erased` is 10.

#include "crane_fn.h"
#include <cstdint>
#include <functional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct UncurryResAnyCast {
  template <typename E, typename A> struct res {
    // TYPES
    struct ROk {
      A a;
    };

    struct RErr {
      E m;
    };

    using variant_t = std::variant<ROk, RErr>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    res() {}

    explicit res(ROk _v) : v_(std::move(_v)) {}

    explicit res(RErr _v) : v_(std::move(_v)) {}

    template <typename U0, typename U1>
      requires crane_convertible<E, const U0 &> &&
               crane_convertible<A, const U1 &>
    res(const res<U0, U1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename res<U0, U1>::ROk>(_other.v())) {
              const auto &[a] = std::get<typename res<U0, U1>::ROk>(_other.v());
              return ROk{[&]() -> A {
                if constexpr (crane_convertible<A, const U1 &>) {
                  return crane_convert<A>(a);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[m] =
                  std::get<typename res<U0, U1>::RErr>(_other.v());
              return RErr{[&]() -> E {
                if constexpr (crane_convertible<E, const U0 &>) {
                  return crane_convert<E>(m);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            }
          }()) {}

    static res<E, A> rok(A a) { return res<E, A>(ROk{std::move(a)}); }

    static res<E, A> rerr(E m) { return res<E, A>(RErr{std::move(m)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename E, typename A, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const A &> &&
             std::is_invocable_r_v<P, G &, const E &>
  static P res_rect(F &&rOk, G &&rErr, const res<E, A> &r) {
    if (std::holds_alternative<typename res<E, A>::ROk>(r.v())) {
      const auto &[a] = std::get<typename res<E, A>::ROk>(r.v());
      return rOk(a);
    } else {
      const auto &[m] = std::get<typename res<E, A>::RErr>(r.v());
      return rErr(m);
    }
  }

  template <typename E, typename A, typename P, typename F, typename G>
  static P res_rec(F &&rOk, G &&rErr, const res<E, A> &r) {
    return res_rect<E, A, P>(rOk, rErr, r);
  }

  template <typename R = void> using curried = crane::obj;

  template <typename R>
  static res<uint64_t, R> uncurry_res(uint64_t n, curried<res<uint64_t, R>> r) {
    if (n == 0) {
      return crane_any_cast<res<uint64_t, R>>(std::move(r));
    }
    uint64_t k = n - 1;
    return uncurry_res<R>(k, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                                 std::move(r))(UINT64_C(1)));
  }

  template <typename A, typename B>
  static curried<B>
  curried_map(uint64_t n, std::type_identity_t<crane::fn<B(A)>> g,
              curried<A> a) {
    if (n == 0) {
      return crane_call_erased(g, std::move(a));
    }
    uint64_t k = n - 1;
    return crane_erase_fn([=, a = std::move(a), g = std::move(g)](uint64_t v) {
      return curried_map<A, B>(
          k, g, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(a)(v));
    });
  }

  static inline const uint64_t test = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto erased_fn = crane::immortal(
        crane_erase_fn([](uint64_t a, uint64_t b) { return a + b + 7; }));
    auto &&_sv = uncurry_res<uint64_t>(
        2, curried_map<uint64_t, res<uint64_t, uint64_t>>(
               2,
               [](uint64_t x) { return res<uint64_t, uint64_t>::rok(x); },
               erased_fn));
    if (std::holds_alternative<res<uint64_t, uint64_t>::ROk>(_sv.v())) {
      const auto &[v] = std::get<res<uint64_t, uint64_t>::ROk>(_sv.v());
      return v;
    } else {
      const auto &[m] = std::get<res<uint64_t, uint64_t>::RErr>(_sv.v());
      return m;
    }
  }();
  /// The action's `ROk` built under `UncurryResAnyCast::curried`'s type, at the
  /// erased instantiation.
  static inline const uint64_t test_erased = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto erased_fn =
        crane::immortal(crane_erase_fn([](uint64_t a, uint64_t b) {
          return res<crane::obj, crane::obj>::rok(a + b + 8);
        }));
    auto &&_sv = uncurry_res<uint64_t>(2, erased_fn);
    if (std::holds_alternative<res<uint64_t, uint64_t>::ROk>(_sv.v())) {
      const auto &[v] = std::get<res<uint64_t, uint64_t>::ROk>(_sv.v());
      return v;
    } else {
      const auto &[m] = std::get<res<uint64_t, uint64_t>::RErr>(_sv.v());
      return m;
    }
  }();
};
