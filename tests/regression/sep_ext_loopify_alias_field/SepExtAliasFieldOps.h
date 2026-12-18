#pragma once
/// @file

#include "crane_fn.h"
#include <stdexcept>
#include <utility>

namespace SepExtAliasFieldOps {
/// The operator type, an alias of it, and a box; see `SepExtLoopifyAliasField`.
enum class Op { OPADD, OPSUB };
using opa = Op;

template <typename A> struct Box {
  // DATA
  A a0;

  // ACCESSORS
  Box<A> clone() const { return {a0}; }

  template <typename U>
    requires crane_convertible<U, const A &>
  operator Box<U>() const {
    return {[&]() -> U {
      if constexpr (crane_convertible<U, const A &>) {
        return crane_convert<U>(a0);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static Box<A> box0(A a0) { return {std::move(a0)}; }
};
} // namespace SepExtAliasFieldOps
