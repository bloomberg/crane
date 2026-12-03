#pragma once
/// @file
/// Regression for a Crane bug found extracting qedb (`QCert/ForeignRuntime.v`'s
/// `qedb_foreign_data`): the instance `i` of the file module
/// `InstanceStructAfterModuleRuntime`, lifted out of the module's struct to
/// namespace scope, was emitted after that struct, with only `struct i;` before
/// it, while the module's `static uint64_t f(const E<i::T> &x);` named `i::T`:
/// `error: incomplete type 'i' named in nested name specifier`. A `Module` in
/// one file nests `i` in its struct, in Rocq's order, and compiled. Fixed by
/// writing a lifted instance's struct ahead of its module's struct, as the
/// nested one is; a method whose body calls the module's functions
/// (`size := size_bool`) is declared in the instance's struct and defined after
/// the module's. Expected: `m = 1`.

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

struct i {
  using T = bool;
  static constexpr uint64_t size(bool b);
};

static_assert(C<i>);

struct InstanceStructAfterModuleRuntime {
  static uint64_t size_bool(bool b);
  static uint64_t f(const E<i::T> &x);
};

inline constexpr uint64_t i::size(bool b) {
  return InstanceStructAfterModuleRuntime::size_bool(b);
}

struct InstanceStructAfterModule {
  static inline const uint64_t m =
      InstanceStructAfterModuleRuntime::f(E<i::T>::e0(true));
};
