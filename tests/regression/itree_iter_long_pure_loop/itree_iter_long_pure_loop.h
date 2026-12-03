#pragma once
/// @file

#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

template <typename A, typename B> struct Sum;

struct ItreeIterLongPureLoop {
  static std::shared_ptr<ITree<Sum<uint64_t, uint64_t>>> step(uint64_t n);
  static std::shared_ptr<ITree<uint64_t>> count_down(uint64_t n);
  static std::shared_ptr<ITree<uint64_t>> after_taus(uint64_t n);
};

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
