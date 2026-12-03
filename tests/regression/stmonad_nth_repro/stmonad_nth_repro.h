#pragma once
/// @file

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>
#include <variant>

template <typename Inst, typename I>
concept RefClass = requires {
  { Inst::refToIx(std::declval<crane::obj>()) } -> std::convertible_to<I>;
};

struct RefNat {
  // DATA
  uint64_t a;

  // ACCESSORS
  RefNat clone() const { return {a}; }

  // CREATORS
  static RefNat mkrefnat(uint64_t a) { return {a}; }

  uint64_t refToIxNat() const {
    const auto &[i] = *this;
    return i;
  }
};

struct nat_ref {
  static uint64_t refToIx(crane::obj _p_r) {
    RefNat r = crane::any_cast<RefNat>(_p_r);
    return r.refToIxNat();
  }
};

static_assert(RefClass<nat_ref, uint64_t>);

template <typename I> struct MyEvent {
  // DATA
  uint64_t v_0;

  // ACCESSORS
  MyEvent<I> clone() const { return {v_0}; }

  template <typename U> operator MyEvent<U>() const { return {v_0}; }

  // CREATORS
  static MyEvent<I> newref(uint64_t v_0) { return {v_0}; }
};

uint64_t newOnly();
