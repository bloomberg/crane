#pragma once
/// @file
/// Under Crane Separate Extraction, a type class method called at a concrete
/// instance inside a Module was spelled as a member of a temporary,
/// `mon_bool()::mop(false, true)`, which does not parse: the whole-program
/// pre-scan registered every non-function value in a struct as a static
/// accessor, the instance among them, though an instance is written as a
/// struct. The pre-scan now leaves instances out, and the call is
/// `mon_bool::mop(false, true)`. Found by cranefuzz (round 46, FZ_SEP mode,
/// through the generator's Mon class and mconcat). Expected: compiles; `r = 1`.

#include <concepts>
#include <cstdint>
#include <utility>

namespace SepExtInstanceMethodCall {
template <typename I, typename A>
concept Mon = requires {
  { I::munit() } -> std::convertible_to<A>;
  { I::mop(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<A>;
};

struct SepMon {
  struct mon_bool {
    static constexpr bool munit() { return false; }

    static constexpr bool mop(bool b1, bool b2) { return b1 || b2; }
  };

  static_assert(Mon<mon_bool, bool>);

  static const uint64_t &r() {
    static const uint64_t v =
        (mon_bool::mop(false, true) ? UINT64_C(1) : UINT64_C(0));
    return v;
  }
};
} // namespace SepExtInstanceMethodCall
