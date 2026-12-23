#pragma once
/// @file

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>

template <typename Inst, typename I>
concept RefClass = requires {
  { Inst::mkRef(std::declval<I>()) } -> std::convertible_to<crane::obj>;
};

struct RefNat {
  // DATA
  uint64_t idx;

  // ACCESSORS
  RefNat clone() const { return {idx}; }

  // CREATORS
  static RefNat mkref(uint64_t idx) { return {idx}; }
};

struct nat_ref {
  static crane::obj mkRef(uint64_t i) { return RefNat::mkref(i); }
};

static_assert(RefClass<nat_ref, uint64_t>);
uint64_t test_new();
