#pragma once
/// @file
/// ## Binary Numerical Datatypes

#define CRANE_NON_ATOMIC_RC 1
#include "rc.h"
#include "shared_variant.h"
#include <utility>

namespace BinNums {
/// `positive` is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in
/// `positive` will also be denoted using a decimal notation; e.g. `6%positive`
/// will abbreviate `xO (xI xH)`.
struct Positive {
  // TYPES
  struct XI {
    crane::shared_box<Positive> a0;
  };

  struct XO {
    crane::shared_box<Positive> a0;
  };

  struct XH {};

  using variant_t = crane::shared_variant<XI, XO, XH>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Positive() {}

  explicit Positive(XI _v) : v_(std::move(_v)) {}

  explicit Positive(XO _v) : v_(std::move(_v)) {}

  explicit Positive(XH _v) : v_(_v) {}

  static Positive xi(Positive a0) {
    return Positive(XI{crane::shared_box<Positive>::make(std::move(a0))});
  }

  static Positive xo(Positive a0) {
    return Positive(XO{crane::shared_box<Positive>::make(std::move(a0))});
  }

  static Positive xh() { return Positive(XH{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};
} // namespace BinNums
