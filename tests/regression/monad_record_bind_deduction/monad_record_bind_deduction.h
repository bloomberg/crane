#pragma once
/// @file
/// A record holds the operations of a monad, polymorphic in the types they are
/// used at, and is made for `option`. The projection is a template of `M`, `A`
/// and `B`, and the call writes those C++ cannot deduce. Next to
/// `record_rank2_field_poly_ctor`, whose fields are read at one type. Found by
/// cranefuzz round 59 (hand probe). Expected: `t = 3`.

#include "crane_fn.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>

struct MonadRecordBindDeduction {
  template <typename M> struct monad {
    crane::fn<M(crane::obj)> mret;
    crane::fn<M(M, crane::fn<M(crane::obj)>)> mbind;

    // ACCESSORS
    template <typename U> operator monad<U>() const {
      return {crane_convert<crane::fn<U(crane::obj)>>(mret),
              crane_convert<crane::fn<U(U, crane::fn<U(crane::obj)>)>>(mbind)};
    }
  };

  template <template <typename> class M, typename A>
  static M<A> mret(const monad<M<crane::obj>> &m, const A &x) {
    return crane_container_cast<M<A>>(m.mret(x));
  }

  template <template <typename> class M, typename A, typename B, typename F>
  static M<B> mbind(const monad<M<crane::obj>> &m, M<A> x, F &&x0) {
    return crane_container_cast<M<B>>(
        m.mbind(crane_container_cast<M<crane::obj>>(std::move(x)),
                crane_erase_fn<M<crane::obj>>(x0)));
  }

  static inline const monad<std::optional<crane::obj>> opt =
      monad<std::optional<crane::obj>>{
          crane_erase_fn<std::optional<crane::obj>>([](const auto &x) {
            return std::make_optional<crane::obj>(crane::obj(x));
          }),
          []<typename X>(const std::optional<X> &m,
                         const crane::fn<std::optional<X>(X)> &k)
              -> std::optional<crane::obj> {
            if (m.has_value()) {
              const auto &x = *m;
              return crane_call_erased(k, x);
            } else {
              return std::optional<X>();
            }
          }};
  static inline const uint64_t t = []() -> uint64_t {
    auto _cs = mbind<std::optional, uint64_t, uint64_t>(
        opt, std::make_optional<uint64_t>(UINT64_C(1)),
        [](uint64_t x) { return mret<std::optional>(opt, x + 2); });
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n;
    } else {
      return 0;
    }
  }();
};
