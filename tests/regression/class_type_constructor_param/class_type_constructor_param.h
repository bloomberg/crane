#pragma once
/// @file

#include "fn.h"
#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>

/// A typeclass parameterised by a type constructor
/// (\`Container (F : Type -\> Type)\`). The higher-kinded parameter is demoted
/// to a promoted associated type holding the element-erased carrier, so the
/// concept, the instance and the method wrappers all agree.

template <typename I>
concept Container = requires {
  typename I::template F<crane::obj>;
  {
    I::template cmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
  {
    I::template cwrap<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
  {
    I::template cout<crane::obj>(
        std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<crane::obj>;
};

struct ClassTypeConstructorParam {
  template <Container ContainerI, typename A, typename B, typename F>
  static typename ContainerI::template F<B>
  cmap(F &&x, typename ContainerI::template F<A> x0) {
    return ContainerI::template cmap<A, B>(x, std::move(x0));
  }

  template <Container ContainerI, typename A>
  static typename ContainerI::template F<A> cwrap(const A &x) {
    return ContainerI::template cwrap<A>(x);
  }

  template <Container ContainerI, typename A>
  static A cout(typename ContainerI::template F<A> x) {
    return ContainerI::template cout<A>(std::move(x));
  }

  struct IdC {
    template <typename A0> using F = A0;

    template <typename A0, typename A1>
    static A1 cmap(crane::fn<A1(A0)> f, A0 a0) {
      return f(std::move(a0));
    }

    template <typename A0> static A0 cwrap(A0 x) { return x; }

    template <typename A0> static A0 cout(A0 x) { return x; }
  };

  static_assert(Container<IdC>);
  static inline const uint64_t go =
      IdC::template cout<uint64_t>(IdC::template cmap<uint64_t, uint64_t>(
          [](uint64_t n) { return n + 1; },
          IdC::template cwrap<uint64_t>(UINT64_C(4))));
};
