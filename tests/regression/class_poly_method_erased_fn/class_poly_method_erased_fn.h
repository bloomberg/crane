#pragma once
/// @file

#include "fn.h"
#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>

/// A typeclass method polymorphic in its own type argument
/// (\`forall A, (A -\> A) -\> A -\> A\`): the instance takes the erased
/// \`std::function\<std::any(std::any)\>\`, so the projection must adapt the
/// caller's concrete closure to it.

template <typename I>
concept Mapper = requires {
  {
    I::template mapf<crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<crane::obj>())
  } -> std::convertible_to<crane::obj>;
};

struct ClassPolyMethodErasedFn {
  template <Mapper MapperI, typename A, typename F0>
  static A mapf(F0 &&x, const A &x0) {
    return MapperI::template mapf<A>(x, x0);
  }

  struct Twice {
    template <typename CraneA0>
    static CraneA0 mapf(crane::fn<CraneA0(CraneA0)> f, CraneA0 x) {
      return f(f(std::move(x)));
    }
  };

  static_assert(Mapper<Twice>);
  static inline const uint64_t go = Twice::template mapf<uint64_t>(
      [](uint64_t n) { return n + 3; },
      UINT64_C(1));
};
