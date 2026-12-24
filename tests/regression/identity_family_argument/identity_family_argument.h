#pragma once
/// @file
/// The identity constructor, `idm X := X`, given where a function takes any
/// type constructor. Written at the erased element it would be the bare box,
/// which `crane::rebind_t` keeps erased, so the call passes the tag
/// `crane::identity_family`, which read at `X` is `X`: as the argument's
/// constructor (`t1`), as the result's (`t2`), and as both (`t3`). See
/// function_type_family_argument, the same with a function type. Expected:
/// extracts under `CRANE_CHECK_IR`; `t1 = 7`, `t2 = 9`, `t3 = 5`.

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct IdentityFamilyArgument {
  template <typename F, typename G, typename H, typename X, typename I,
            typename J>
  static crane::rebind_t<H, X> compose(I &&a, J &&b, crane::rebind_t<F, X> x) {
    return b(std::type_identity<X>{}, a(std::type_identity<X>{}, std::move(x)));
  }

  template <typename A> using idm = A;
  template <typename A> using rd = crane::fn<A(uint64_t)>;

  template <typename X> static rd<X> const_(X x) {
    return [=, x = std::move(x)](uint64_t) { return x; };
  }

  template <typename X> static rd<X> later(std::type_identity_t<rd<X>> r) {
    return [=, r = std::move(r)](uint64_t s) { return r(s + 2); };
  }

  template <typename X>
  static idm<X> back(const std::type_identity_t<rd<X>> &r) {
    return r(UINT64_C(0));
  }

  template <typename X> static idm<X> idf(X x) { return x; }

  static inline const uint64_t t1 =
      compose<crane::identity_family, rd<crane::obj>, rd<crane::obj>, uint64_t>(
          []<typename X>(std::type_identity<X>, idm<X> x) -> rd<X> {
            return const_<X>(std::move(x));
          },
          []<typename X>(std::type_identity<X>,
                         std::type_identity_t<rd<X>> x) -> rd<X> {
            return later<X>(std::move(x));
          },
          UINT64_C(7))(UINT64_C(1));
  static inline const uint64_t t2 = compose<
      crane::identity_family, rd<crane::obj>, crane::identity_family, uint64_t>(
      []<typename X>(std::type_identity<X>, idm<X> x) -> rd<X> {
        return const_<X>(std::move(x));
      },
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<rd<X>> &x) -> idm<X> {
        return back<X>(x);
      },
      UINT64_C(9));
  static inline const uint64_t t3 =
      compose<crane::identity_family, crane::identity_family,
              crane::identity_family, uint64_t>(
          []<typename X>(std::type_identity<X>, idm<X> x) -> idm<X> {
            return idf<X>(std::move(x));
          },
          []<typename X>(std::type_identity<X>, idm<X> x) -> idm<X> {
            return idf<X>(std::move(x));
          },
          UINT64_C(5));
};
