#pragma once
/// @file
/// Found by Ephyra round 28. Variant of round 25's `fn_list_state_alias_fit`
/// (fixed for the generic `List`): a typed-mapped container (`maybe A` as
/// `std::optional`, a test-local `TypeMapping`) at an element type ending in
/// a function-type alias, `nat -> st nat` with `st A := nat -> A * nat`,
/// read by a mapped operation (mb_get, <tt>_m\.has_value() \? *_m : _d</tt>).
/// The
/// `Nothing` literal's component was spelled flat through the alias,
/// `std::optional<crane::fn<std::pair<uint64_t, uint64_t>(uint64_t,
/// uint64_t)>>`, while the default lambda was converted to the curried
/// `crane::fn<st<uint64_t>(uint64_t)>`, so the conditional's operands
/// disagreed ("incompatible operand types").
///
/// Fixed: the parameter's type and the literal's annotation differed in the
/// erased term argument extraction writes in each type argument's place,
/// which a typed mapping never reads, so the two were not seen as one type
/// regrouped; a typed-mapped type now carries no term arguments
/// (<tt>Types\.cpp_ir_of_core_type</tt>).  And a custom constructor whose
/// annotation is the slot's type regrouped through an alias is built at
/// the slot's type arguments, as a generated inductive's is
/// (<tt>Construction\.gen_expr_custom_cons</tt>).
///
/// Expected: compiles, `result = 4`.

#include "fn.h"
#include <cstdint>
#include <optional>
#include <utility>

struct MappedComponentAliasFlat {
  template <typename a> using st = crane::fn<std::pair<a, uint64_t>(uint64_t)>;

  template <typename T1> static st<T1> sret(T1 a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  static inline const uint64_t result =
      [](const auto &_m, auto _d) { return _m.has_value() ? *_m : _d; }(
          std::optional<crane::fn<st<uint64_t>(uint64_t)>>{},
          crane::fn<st<uint64_t>(uint64_t)>(sret<uint64_t>))(UINT64_C(4))(
          UINT64_C(5))
                                                                           .first;
};
