#pragma once
/// @file
/// Regression (from qedb's verified SQL parser): a value whose type is a
/// type-level fixpoint (`tuple n`, computed by recursion on `n`) is a
/// `crane::obj`, and its components are boxes stored at the canonical erased
/// shape. Matching on one, here `fst vs : res nat`, opens the component at that
/// shape (`res<crane::obj>`) and matches there, so the C++ compiles and `test`
/// is 7.

#include "crane_fn.h"
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct TypefixTupleMatchObj {
  template <typename A> struct res {
    // TYPES
    struct ROk {
      A a;
    };

    struct RErr {
      uint64_t m;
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

    template <typename U>
      requires crane_convertible<A, const U &>
    res(const res<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename res<U>::ROk>(_other.v())) {
              const auto &[a] = std::get<typename res<U>::ROk>(_other.v());
              return ROk{[&]() -> A {
                if constexpr (crane_convertible<A, const U &>) {
                  return crane_convert<A>(a);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[m] = std::get<typename res<U>::RErr>(_other.v());
              return RErr{m};
            }
          }()) {}

    static res<A> rok(A a) { return res<A>(ROk{std::move(a)}); }

    static res<A> rerr(uint64_t m) { return res<A>(RErr{m}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const A &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P res_rect(F &&rOk, G &&rErr, const res<A> &r) {
    if (std::holds_alternative<typename res<A>::ROk>(r.v())) {
      const auto &[a] = std::get<typename res<A>::ROk>(r.v());
      return rOk(a);
    } else {
      const auto &[m] = std::get<typename res<A>::RErr>(r.v());
      return rErr(m);
    }
  }

  template <typename A, typename P, typename F, typename G>
  static P res_rec(F &&rOk, G &&rErr, const res<A> &r) {
    return res_rect<A, P>(rOk, rErr, r);
  }

  using tuple = crane::obj;
  static uint64_t first_err(uint64_t n, tuple x);
  static inline const uint64_t test =
      first_err(2, std::make_pair(crane::obj(res<crane::obj>::rok(UINT64_C(3))),
                                  crane::obj(std::make_pair(
                                      crane::obj(res<crane::obj>::rerr(7)),
                                      crane::obj(std::monostate{})))));
};
