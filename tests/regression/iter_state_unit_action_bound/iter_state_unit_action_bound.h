#pragma once
/// @file
/// The state of an `ITree.iter` holds an action answering `unit`, and a step
/// binds an action that answers the next one. The variable bound and the state
/// are of one type, `crane::fn<std::monostate()>`. Found by cranefuzz round 59
/// (FZ_EFFX). Expected: `t` prints "qa" and answers 4.

#include <crane_itree.h>
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct IterStateUnitActionBound {
  static uint64_t t();
};
