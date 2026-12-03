#pragma once
/// @file
/// Crane bug, found extracting qedb (`QCert/ForeignRuntime.v`'s
/// `qedb_foreign_data`), after the fixes for `class_field_type_qualified` and
/// `class_field_value_at_instance_type`: the instance `i` of the file module
/// `InstanceStructAfterModuleRuntime` is emitted as a struct after the module's
/// struct, with only `struct i;` before it, but the module's
/// `static uint64_t f(const E<i::T> &x);` names `i::T`:
/// `error: incomplete type 'i' named in nested name specifier`. Needs the
/// instance in a file module of its own (a `Module` in one file keeps `i`
/// nested and compiles) and a field whose value is one of that module's
/// functions (with `n : nat` instead of `size`, `f` becomes a method and it
/// compiles). In qedb the same struct also comes out with a ToString field
/// aliased to an unrelated type and an `EqDec<T3>` naming an undeclared `T3`.
/// Expected: `m = 1`. Present at 26230590f.

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>
#include <variant>

using T = crane::obj;
template <typename I>
concept C = requires {
  typename I::T;
  { I::size(std::declval<typename I::T>()) } -> std::convertible_to<uint64_t>;
};

template <typename T> struct E {
  // DATA
  T a0;

  // ACCESSORS
  E<T> clone() const { return {a0}; }

  template <typename U> operator E<U>() const { return {a0}; }

  // CREATORS
  static E<T> e0(T a0) { return {std::move(a0)}; }
};

struct i;

struct InstanceStructAfterModuleRuntime {
  static uint64_t size_bool(bool b);
  static uint64_t f(const E<i::T> &x);
};

struct i {
  using T = bool;

  static constexpr uint64_t size(bool b) {
    return InstanceStructAfterModuleRuntime::size_bool(b);
  }
};

static_assert(C<i>);

struct InstanceStructAfterModule {
  static inline const uint64_t m =
      InstanceStructAfterModuleRuntime::f(E<i::T>::e0(true));
};
