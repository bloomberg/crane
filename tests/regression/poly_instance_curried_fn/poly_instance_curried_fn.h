#pragma once
/// @file
/// Found by Ephyra round 24 (through the generator's own typed mappings:
/// `mb_of_opt : option A -> maybe A` at `A := option bool -> nat -> nat`;
/// the mapping is not needed). A polymorphic function over `option A` at
/// `A := bool -> nat -> nat`: Crane instantiated the template at the
/// curried `crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>` while values
/// of type `bool -> nat -> nat` are the flat
/// `crane::fn<uint64_t(bool, uint64_t)>`, and converted only some of them:
/// `id2 None` passed the `None` built flat ("no matching function for call
/// to 'id2'"), <tt>match id2 o with Some f =\> \.\.\.</tt> bound the field flat
/// from
/// the curried result, and `id2 o` compiled through a `crane_convert` each
/// way that the typed-fit check refused ("(argument, convert)").
///
/// Fixed: a type variable instantiated at a function type was spelled
/// curried, as a template argument and wherever a declaration names the
/// variable (Arrow_site Through_tvar), while values of the type are
/// spelled flat in every declared position.  A type argument is now
/// spelled as the values of its type are
/// (<tt>Types\.template_arg_of_core_type</tt>
/// at `Declared`, <tt>Calls\.spell_as_declared</tt>); the arrows a declaration
/// writes are one group and the instantiated variable's own arrows the
/// next (`Declared_at n`).
///
/// Expected: compiles and extracts under `CRANE_CHECK_IR`; `result = 4`.

#include "fn.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>

struct PolyInstanceCurriedFn {
  template <typename T1> static std::optional<T1> id2(std::optional<T1> o) {
    return o;
  }

  static inline const std::optional<crane::fn<uint64_t(bool,
                                                       uint64_t)>> none_const =
      id2<crane::fn<uint64_t(bool, uint64_t)>>(
          std::optional<crane::fn<uint64_t(bool, uint64_t)>>());
  static std::optional<crane::fn<uint64_t(bool, uint64_t)>> none_fn(bool _x);
  static uint64_t
  use_result(std::optional<crane::fn<uint64_t(bool, uint64_t)>> o);
  static std::optional<crane::fn<uint64_t(bool, uint64_t)>>
  pass(std::optional<crane::fn<uint64_t(bool, uint64_t)>> x0_);
  static inline const uint64_t result = []() -> uint64_t {
    if (none_const.has_value()) {
      const crane::fn<uint64_t(bool, uint64_t)> &_x = *none_const;
      return 0;
    } else {
      auto _cs = none_fn(true);
      if (_cs.has_value()) {
        const crane::fn<uint64_t(bool, uint64_t)> &_x = *_cs;
        return 0;
      } else {
        return 1;
      }
    }
  }() +
   use_result(pass(std::make_optional<crane::fn<uint64_t(bool, uint64_t)>>(
       crane::fn<uint64_t(bool, uint64_t)>([](bool b, uint64_t n) -> uint64_t {
         if (b) {
           return n + 2;
         } else {
           return 0;
         }
       }))));
};
