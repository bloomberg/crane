#pragma once
/// @file
/// Found by Ephyra round 28. `twice` passed unapplied as `twice`'s step,
/// `twice twice g`, the result itself the step of an outer `twice`, at
/// `A := (nat -> nat) -> nat -> nat`. The unapplied `twice` was
/// eta-expanded to a lambda taking `_ec0` at the flat
/// `crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>` and
/// returning a flat two-argument lambda, while the inner `twice`'s template
/// argument was the curried
/// `crane::fn<crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>`;
/// inside, `twice<crane::fn<uint64_t(uint64_t)>>(_ec0, _ec1)` did not match
/// either ("no matching function for call to 'twice'").
///
/// Fixed: a global named as a value is compared with its slot at the call's
/// grouping (<tt>Calls\.argument_position</tt>), and its eta adapter takes the
/// parameters its declaration groups, at the type arguments its use
/// writes (<tt>Coerce\.declared_cpp</tt>, <tt>Types\.spell_as_declared</tt>):
/// `twice`'s step as `crane::fn<F(F)>`, not two arguments in one group.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct TwiceTwiceEtaFlat {
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  static inline const uint64_t result = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        twice<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [](
                crane::fn<crane::fn<uint64_t(uint64_t)>(
                    crane::fn<uint64_t(uint64_t)>)> _ec0) {
              return [=, _ec0 = std::move(_ec0)](
                  crane::fn<uint64_t(uint64_t)> _ec1) {
                return twice<crane::fn<uint64_t(uint64_t)>>(_ec0, _ec1);
              };
            },
            [](crane::fn<uint64_t(uint64_t)> h) {
              return [=, h = std::move(h)](uint64_t n) { return h(n) + 1; };
            }),
        [](uint64_t n) { return n; })(UINT64_C(0));
  }();
};
