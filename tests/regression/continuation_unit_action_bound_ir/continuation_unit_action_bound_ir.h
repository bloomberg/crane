#pragma once
/// @file
/// A polymorphic function in continuation-passing style binds an action and
/// hands its answer to the continuation; it is used at an action answering
/// `unit`. Found by cranefuzz round 59 (hand probe). Expected: `t` prints "a"
/// and answers 1.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

struct ContinuationUnitActionBoundIr {
  template <typename A>
  using cont = crane::fn<uint64_t(crane::fn<uint64_t(A)>)>;

  template <typename A>
  static cont<A> clift(std::type_identity_t<crane::fn<A()>> m) {
    return [=, m = std::move(m)](const crane::fn<uint64_t(A)> &k) {
      return k(m());
    };
  }

  static uint64_t t();
};
