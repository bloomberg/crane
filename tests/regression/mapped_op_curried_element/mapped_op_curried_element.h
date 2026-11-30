#pragma once
/// @file
/// Found by Ephyra round 24 (whose generator writes its own typed
/// mappings). A variant of round 23's `deque_fold_curried_acc`: an
/// operation mapping whose template mixes a value of the element type `A`
/// with a stored element, at `A := nat -> nat -> nat`.  The stored element
/// is the flat `crane::fn<uint64_t(uint64_t, uint64_t)>`, but the value
/// Crane passed or built for `A` was the curried
/// `crane::fn<crane::fn<uint64_t(uint64_t)>(uint64_t)>` (or a lambda
/// returning a lambda):
///
/// - `deque_map`: <tt>Mapping\.DequeList</tt>'s `map` with an identity step
/// over a
/// list of two-argument functions: the step was eta-expanded curried and
/// <tt>_r\.push_back(_f(_x))</tt> had no conversion to the flat element.
/// - `maybe_get`: a test-local `OperationMapping` of
/// `mb_get : maybe A -> A -> A` as <tt>_m\.has_value() \? *_m : _d</tt>:
/// "incompatible operand types".
///
/// Fixed: a type variable instantiated at a function type was spelled
/// curried, as a template argument and wherever a declaration names the
/// variable (Arrow_site Through_tvar), while values of the type are
/// spelled flat in every declared position.  A type argument is now
/// spelled as the values of its type are
/// (<tt>Types\.template_arg_of_core_type</tt>
/// at `Declared`, <tt>Calls\.spell_as_declared</tt>); the arrows a declaration
/// writes are one group and the instantiated variable's own arrows the
/// next (`Declared_at n`).  The step is now
/// `[](crane::fn<uint64_t(uint64_t, uint64_t)> g) { return g; }` and the
/// default a flat `crane::fn`.
///
/// Expected: compiles; `deque_map [plus; minus] = 2`,
/// `maybe_get (Just plus) = 3`, `maybe_get Nothing = 1`.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <numeric>
#include <optional>
#include <type_traits>
#include <utility>

struct MappedOpCurriedElement {
  static uint64_t
  deque_map(const std::deque<crane::fn<uint64_t(uint64_t, uint64_t)>> &l);
  static uint64_t
  maybe_get(const std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>> &m);
  static inline const uint64_t result =
      deque_map([](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(
          crane::fn<uint64_t(uint64_t, uint64_t)>(
              [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; }),
          [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(
              crane::fn<uint64_t(uint64_t, uint64_t)>([](uint64_t _x0,
                                                         uint64_t _x1)
                                                          -> uint64_t {
                return std::sub_sat(_x0, _x1);
              }),
              std::deque<crane::fn<uint64_t(uint64_t, uint64_t)>>{}))) *
      100 +
      maybe_get(std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>>{
          crane::fn<uint64_t(uint64_t, uint64_t)>(
              [](uint64_t _x0,
                 uint64_t _x1) -> uint64_t { return _x0 + _x1; })}) *
      10 +
      maybe_get(std::optional<crane::fn<uint64_t(uint64_t, uint64_t)>>{});
};
