#pragma once
/// @file
/// A constructor field typed by the class field `T` takes the type the instance
/// `i` gives it, `op`, where `g : @e i -> nat` names `i` only in its type:
/// `e`'s payload is spelled `i::T`, so `i` is a dependency of `g` though no
/// Core term names it. It used to be left out, and the field fell back to the
/// file-scope alias `crane::obj`, which `f : op -> nat` cannot take. Found
/// extracting qedb (Q*cert's `foreign_runtime` pattern), the layer after
/// `class_field_type_qualified`.

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>
#include <variant>

using T = crane::obj;
template <typename I>
concept C = requires {
  typename I::T;
  { I::n() } -> std::convertible_to<uint64_t>;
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

enum class Op { A, B };

struct i {
  using T = Op;

  static constexpr uint64_t n() { return 0; }
};

static_assert(C<i>);

struct ClassFieldValueAtInstanceType {
  static uint64_t f(Op x);
  static uint64_t g(const E<i::T> &x);
  static inline const uint64_t m = g(E<i::T>::e0(Op::B));
};
