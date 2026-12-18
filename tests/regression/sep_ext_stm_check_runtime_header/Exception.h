#pragma once
/// @file
/// ## Exception event

#include "crane_fn.h"
#include <stdexcept>
#include <utility>

namespace Exception {
/// Throw exceptions of type `Err`.
template <typename Err> struct ExceptE {
  // DATA
  Err a0;

  // ACCESSORS
  ExceptE<Err> clone() const { return {a0}; }

  template <typename U>
    requires crane_convertible<U, const Err &>
  operator ExceptE<U>() const {
    return {[&]() -> U {
      if constexpr (crane_convertible<U, const Err &>) {
        return crane_convert<U>(a0);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static ExceptE<Err> Throw_(Err a0) { return {std::move(a0)}; }
};
} // namespace Exception
