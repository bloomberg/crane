#pragma once
/// @file
/// Crane bug: a definition whose type is an alias for a rank-2 function type --
/// a Church encoding such as `clist A := forall R, (A -> R -> R) -> R -> R` --
/// cannot be used as a value. Its function-typed parameter is generalised to
/// `template <typename F0> F0&&`, which makes the definition a function
/// template, and the places that use it as a value name that template bare:
/// `crane_erase_global<fnil, crane::obj>()`,
/// `crane_erase_fn<crane::obj>(cnil<uint64_t>)` and `crane_convert<...>(bnat)`
/// all fail to deduce. A definition of type `forall A, (A -> A) -> A -> A`
/// (`regression/rank1_polymorphic_definition`) and an ordinary higher-order
/// definition used as a value work.

#include "fn.h"
#include "obj.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct Rank2AliasDefinitionAsValue {
  template <typename A>
  using clist =
      crane::fn<crane::obj(crane::fn<crane::obj(A, crane::obj)>, crane::obj)>;

  template <typename A, typename R, typename F> static R cnil(F &&, R n) {
    return n;
  }

  template <typename F> static uint64_t csum(F &&l) {
    return l(
        std::type_identity<uint64_t>{},
        [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
        UINT64_C(0));
  }

  using nfold = crane::fn<
      crane::obj(crane::fn<crane::obj(uint64_t, crane::obj)>, crane::obj)>;

  template <typename R, typename F> static R fnil(F &&, R n) { return n; }

  template <typename F> static uint64_t fsum(F &&l) { return csum(l); }

  template <typename A>
  using box = crane::fn<crane::obj(crane::fn<crane::obj(A)>)>;

  template <typename R, typename F> static R bnat(F &&k) {
    return k(UINT64_C(3));
  }

  template <typename F> static uint64_t unbox(F &&b) {
    return b(std::type_identity<uint64_t>{}, [](uint64_t x) { return x; });
  }

  static inline const uint64_t result =
      csum([]<typename R>(
          std::type_identity<R>,
          const std::type_identity_t<crane::fn<R(uint64_t, R)>> &x,
          std::type_identity_t<R> x0) -> R {
        return cnil<uint64_t, R>(x, std::move(x0));
      }) +
      fsum([]<typename R>(
          std::type_identity<R>,
          const std::type_identity_t<crane::fn<R(uint64_t, R)>> &x,
          std::type_identity_t<R> x0) -> R {
        return fnil<R>(x, std::move(x0));
      }) +
      unbox(
          []<typename R>(std::type_identity<R>,
                         const std::type_identity_t<crane::fn<R(uint64_t)>> &x)
              -> R { return bnat<R>(x); });
};
