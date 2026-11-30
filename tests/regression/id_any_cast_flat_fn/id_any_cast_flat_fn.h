#pragma once
/// @file
/// Found by Ephyra round 28. <tt>Datatypes\.id</tt> (whose type is the alias
/// `ID := forall A, A -> A`, so its argument and result are erased to
/// `std::any`) applied to a two-argument function transformer, the result
/// the step of `twice` at `A := (nat -> nat) -> nat -> nat`. The result was
/// cast back with `crane::any_cast` to the flat
/// `crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>`, while
/// `twice`'s template argument wanted the curried
/// `crane::fn<crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>`
/// ("no matching function for call to 'twice'"; under CRANE_CHECK_IR,
/// "coercion position"). The cast itself could not succeed either: the
/// lambda went into the box through `crane_erase_fn`, as the boxed-whole
/// `crane::fn<crane::obj(crane::obj)>`, which a strict cast at the concrete
/// signature does not read.
///
/// Fixed: the recovered callable is regrouped to the slot
/// (<tt>Application\.gen_call_args</tt>,
/// <tt>Cpp_passes\.Coercions\.regroup_curried</tt>,
/// which now regroups a flat value to a curried slot too), the position
/// plan places the coercion where lowering does
/// (<tt>Calls\.argument_position</tt>),
/// and a callable is recovered from a box by the tolerant caster
/// (<tt>Cpp_passes\.Erasure\.tolerant</tt>), which reads a boxed-whole callable
/// at
/// a concrete signature (`crane_any_cast`, `crane_boxed_callable`).

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct Datatypes {
  template <typename T1> static T1 id(T1 x);
};

struct IdAnyCastFlatFn {
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  static inline const uint64_t result = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        Datatypes::template id<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            [](crane::fn<uint64_t(uint64_t)> c) {
              return [=, c = std::move(c)](uint64_t n) { return c(n) + 1; };
            }),
        [](uint64_t n) { return n; })(UINT64_C(0));
  }();
};

template <typename T1> T1 Datatypes::id(T1 x) { return x; }
